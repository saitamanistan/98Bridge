"""
Simple read-only file viewer for files stored inside PC-98 disk images.

Shows one file's contents in one of three modes:

* **Text** — decoded with the PC-98-aware decoder below (PC-98
  machine-dependent characters become the matching Unicode
  characters) and shown in a normal monospace font.
* **PC-98** — rendered with the pc98-legacy project's own font
  (``pc98font.bin``), drawing the font's glyph bitmaps directly, so
  frames and rules appear exactly as the font defines them.  Only
  available when the font file is found (see "PC-98 font provenance"
  below); ranges the font itself leaves blank stay blank here.
* **Hex** — a plain hex dump.

The mode is auto-detected (text files that use PC-98-specific
sequences open in PC-98 mode when the font is available) and can be
switched by the user at any time.

Used from the Files page of pc98mount.py: the "View File…" button or
double-clicking a file in the tree opens :class:`FileViewerDialog`.
"""

import os
import re

import wx

# Files larger than this are truncated for display (the dialog notes
# when that happens).  Reading itself uses FATFilesystem.read_file(),
# the same API as file extraction.
MAX_VIEW_BYTES = 2 * 1024 * 1024

_BYTES_PER_ROW = 16

# Control characters that are legitimate in DOS text files:
# tab, LF, CR, form feed, and the CP/M EOF marker (0x1A).
_TEXT_CONTROLS = frozenset("\t\n\r\f\x1a")


# =============================================================================
# PC-98 character mapping (codepoint correspondences only — no glyph data)
# =============================================================================
#
# PC-98 text files use two ranges that plain Shift_JIS / CP932
# decoding breaks:
#
# * The single-byte ANK graphics 0x80–0x9F.  In Shift_JIS these byte
#   values are the first half of two-byte sequences, so a decoder
#   either swallows the following byte or fails outright; DOS
#   documents nevertheless use them standalone for ruled lines and
#   block graphics.
# * The two-byte NEC ruled-line set, JIS row 12 (Shift_JIS lead byte
#   0x86 with trail byte 0x9F–0xFE).  CP932 has no mapping for these
#   codes at all, so frames drawn with them — the standard way
#   DOS-era READMEs draw boxes — come out as replacement characters.
#
# The correspondences below were established from published code
# charts for the PC-98 character set and cross-checked against real
# PC-98 documents.  Only codepoint correspondences (facts about the
# encoding) are recorded here; no font or ROM data is reproduced.
#
# ANK graphics: each code's entry follows the segment geometry that
# the pc98-legacy font generator (roms/pc98bios/makefont.py,
# ``graphic_ank_rasterize``) synthesises for that code — lower/left
# block fills growing in eighths, the junction set built from a
# centred vertical/horizontal spine, and four quarter arcs.
ANK_GRAPHIC_UNICODE = {
    # Lower block fills, 1/8 to full (two pixel rows per step).
    0x80: "▁", 0x81: "▂", 0x82: "▃", 0x83: "▄",
    0x84: "▅", 0x85: "▆", 0x86: "▇", 0x87: "█",
    # Left block fills, 1/8 to 7/8 (one pixel column per step).
    0x88: "▏", 0x89: "▎", 0x8A: "▍", 0x8B: "▌",
    0x8C: "▋", 0x8D: "▊", 0x8E: "▉",
    # Junctions and lines (spine = cell centre; corner and
    # T-junction glyphs connect the centre spine to one side edge).
    0x8F: "┼", 0x90: "┴", 0x91: "┬", 0x92: "┤", 0x93: "├",
    0x94: "‾", 0x95: "─", 0x96: "│", 0x97: "▕",
    0x98: "┌", 0x99: "┐", 0x9A: "└", 0x9B: "┘",
    # Quarter arcs.
    0x9C: "╭", 0x9D: "╮", 0x9E: "╰", 0x9F: "╯",
}

# NEC ruled-line set (JIS row 12), by JIS cell (0x24–0x6F).  The set
# holds the same 76 line shapes, in the same order, as Unicode
# U+2500–U+254B (the JIS X 0208 row-8 set carries the identical
# shapes in a different arrangement): straights and dashed lines
# first, then corners, T-junctions and crosses in light/heavy
# sub-variants.  Cells outside 0x24–0x6F are unassigned in this row.
NEC_KEISEN_UNICODE = {0x24 + i: chr(0x2500 + i) for i in range(0x4C)}

# The all-light members of the row-12 set, mapped to the ANK graphic
# code that draws the same junction from single-byte glyphs.  The
# PC-98 font mode uses these (stretched to full width) because they
# are the only ruled-line glyphs the pc98-legacy font contains: its
# JIS row 12 is blank, while the ANK graphics tile exactly.  Heavy,
# double and dashed row-12 cells have no glyph in that font and are
# shown blank in PC-98 font mode (see the provenance note below);
# Text mode still shows them via NEC_KEISEN_UNICODE.
KEISEN_LIGHT_ANK = {
    0x24: 0x95,  # ─ horizontal
    0x26: 0x96,  # │ vertical
    0x30: 0x98,  # ┌
    0x34: 0x99,  # ┐
    0x38: 0x9A,  # └
    0x3C: 0x9B,  # ┘
    0x40: 0x93,  # ├
    0x48: 0x92,  # ┤
    0x50: 0x91,  # ┬
    0x58: 0x90,  # ┴
    0x60: 0x8F,  # ┼
}

# JIS rows (as row bytes) that carry no characters in the PC-98
# character set; a two-byte code landing in one marks the data as
# "not clean PC-98 text" for the UTF-8 disambiguation below.
_UNDEFINED_JIS_ROWS = frozenset((0x29, 0x2A, 0x2B, 0x2E, 0x2F))


def _sjis_to_jis(s1, s2):
    """Convert a Shift_JIS byte pair to its JIS X 0208 (row, cell)."""
    a = s1 - 0x40 if s1 >= 0xE0 else s1
    j1 = ((a - 0x70) << 1) - 1
    if s2 < 0x7F:
        j2 = s2 - 0x1F
    elif s2 < 0x9F:
        j2 = s2 - 0x20
    else:
        j1 += 1
        j2 = s2 - 0x7E
    return j1, j2


def _parse_units(data):
    """Split *data* into PC-98 character units.

    Yields ``("c", byte)`` for bytes below 0x80, ``("s", byte)`` for
    single-byte characters at or above 0x80 (the ANK graphics
    0x80–0x9F used standalone, 0xA0, and halfwidth katakana
    0xA1–0xDF), ``("p", s1, s2)`` for two-byte sequences, and
    ``("x", byte)`` for bytes that start no valid unit.  A lead byte
    followed by an invalid trail byte is reinterpreted as a
    standalone ANK graphic when it is in 0x80–0x9F, which is how DOS
    documents actually use those codes.
    """
    i = 0
    n = len(data)
    while i < n:
        b = data[i]
        if b < 0x80:
            yield ("c", b)
            i += 1
        elif b == 0x80 or 0xA0 <= b <= 0xDF:
            yield ("s", b)
            i += 1
        elif 0x81 <= b <= 0x9F or 0xE0 <= b <= 0xFC:
            if i + 1 < n and (0x40 <= data[i + 1] <= 0x7E
                              or 0x80 <= data[i + 1] <= 0xFC):
                yield ("p", b, data[i + 1])
                i += 2
            elif 0x80 <= b <= 0x9F:
                yield ("s", b)
                i += 1
            else:
                yield ("x", b)
                i += 1
        else:
            yield ("x", b)
            i += 1


def decode_pc98(data):
    """Decode *data* with PC-98 character semantics.

    Returns ``(text, specials, bad, unclean, loose)``: the decoded
    text, the number of PC-98-specific sequences used (standalone
    ANK graphics or NEC row-12 codes), the number of units that had
    to be replaced with U+FFFD, the number of two-byte codes in JIS
    rows the PC-98 character set does not define, and the number of
    units only the PC-98/CP932 interpretation accepts — CP932-only
    pairs outside the NEC rows 12/13, and the standalone bytes 0x80
    and 0xA0, which strict Shift_JIS rejects.  Ordinary pairs are
    decoded with the strict Shift_JIS mapping, as the viewer always
    did; CP932 is the fallback for the NEC/extension ranges.
    """
    parts = []
    specials = bad = unclean = loose = 0
    for unit in _parse_units(data):
        kind = unit[0]
        if kind == "c":
            parts.append(chr(unit[1]))
        elif kind == "s":
            b = unit[1]
            if b == 0xA0:
                parts.append(" ")
                loose += 1
            elif 0xA1 <= b <= 0xDF:
                parts.append(bytes((b,)).decode("cp932"))
            else:
                parts.append(ANK_GRAPHIC_UNICODE[b])
                specials += 1
                if b == 0x80:
                    loose += 1
        elif kind == "p":
            j1, j2 = _sjis_to_jis(unit[1], unit[2])
            if j1 == 0x2C:
                ch = NEC_KEISEN_UNICODE.get(j2)
                if ch is None:
                    parts.append("\ufffd")
                    bad += 1
                else:
                    parts.append(ch)
                    specials += 1
            else:
                if j1 in _UNDEFINED_JIS_ROWS:
                    unclean += 1
                pair = bytes(unit[1:])
                try:
                    parts.append(pair.decode("shift_jis"))
                except UnicodeDecodeError:
                    try:
                        parts.append(pair.decode("cp932"))
                        if j1 != 0x2D:
                            loose += 1
                    except UnicodeDecodeError:
                        parts.append("\ufffd")
                        bad += 1
        else:
            parts.append("\ufffd")
            bad += 1
    return "".join(parts), specials, bad, unclean, loose


def count_pc98_specials(data):
    """How many PC-98-specific sequences *data* contains."""
    return decode_pc98(data)[1]


# =============================================================================
# Pure helpers (no wx widgets — headless-testable)
# =============================================================================

def decode_text(data):
    """Decode *data* as text, PC-98 interpretation first.

    Returns ``(text, encoding_label)``.  Line endings are normalised
    to ``\\n`` and a single trailing DOS EOF marker (0x1A) is dropped.

    98Bridge only ever shows files from PC-98 disk images, so the
    PC-98 decoder is authoritative: when it consumes the data
    cleanly the result is labelled ``shift_jis`` (or ``shift_jis
    (PC-98)`` when PC-98-specific sequences were used).  Genuine
    UTF-8 files are still recognised — UTF-8 wins whenever it
    decodes strictly and the PC-98 reading is not clean.
    """
    text_pc, specials, bad, unclean, loose = decode_pc98(data)
    pc_clean = (bad == 0 and unclean == 0 and loose == 0)
    try:
        text_utf8 = data.decode("utf-8")
    except UnicodeDecodeError:
        text_utf8 = None
    if text_utf8 is not None and not pc_clean:
        text, label = text_utf8, "utf-8"
    elif bad == 0 and unclean == 0:
        text = text_pc
        label = "shift_jis (PC-98)" if specials else "shift_jis"
    elif text_utf8 is not None:
        text, label = text_utf8, "utf-8"
    else:
        text, label = text_pc, "shift_jis (PC-98, lossy)"
    if text.endswith("\x1a"):
        text = text[:-1]
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    return text, label


def looks_like_text(data):
    """Heuristic: True if *data* is probably plain text.

    NUL bytes mark the data as binary, as does content that neither
    the PC-98 decoder consumes cleanly nor strict UTF-8 accepts, or
    stray control characters beyond the ones DOS text files
    legitimately contain.
    """
    if not data:
        return True
    if b"\x00" in data:
        return False
    text, _specials, bad, unclean, _loose = decode_pc98(data)
    if bad != 0 or unclean != 0:
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            return False
    for ch in text:
        if (ord(ch) < 0x20 or ord(ch) == 0x7F) and ch not in _TEXT_CONTROLS:
            return False
    return True


def parse_pc98_cells(data):
    """Parse *data* into display cells for the PC-98 font mode.

    Returns ``(lines, specials)`` where *lines* is a list of lines,
    each a list of cells: ``("a", code)`` is a halfwidth glyph from
    the font's ANK set, ``("k", jis_row, jis_cell)`` a fullwidth
    glyph from its kanji set, ``("e", ank_code)`` a fullwidth
    ruled-line cell drawn from an ANK graphic glyph, and
    ``("b", width)`` a blank of *width* font pixels (8 or 16).
    """
    if data.endswith(b"\x1a"):
        data = data[:-1]
    lines = []
    specials = 0
    for raw_line in re.split(rb"\r\n|\r|\n", data):
        cells = []
        col = 0
        for unit in _parse_units(raw_line):
            kind = unit[0]
            if kind == "c":
                b = unit[1]
                if b == 0x09:
                    n = 8 - (col % 8)
                    cells.extend([("b", 8)] * n)
                    col += n
                elif b < 0x20 or b == 0x7F:
                    cells.append(("b", 8))
                    col += 1
                else:
                    cells.append(("a", b))
                    col += 1
            elif kind == "s":
                b = unit[1]
                if b == 0xA0:
                    cells.append(("b", 8))
                else:
                    if b < 0xA0:
                        specials += 1
                    cells.append(("a", b))
                col += 1
            elif kind == "p":
                j1, j2 = _sjis_to_jis(unit[1], unit[2])
                if j1 == 0x2C:
                    specials += 1
                    ank = KEISEN_LIGHT_ANK.get(j2)
                    if ank is not None:
                        cells.append(("e", ank))
                    else:
                        # Defined in the encoding but not present
                        # in the pc98-legacy font: stays blank.
                        cells.append(("b", 16))
                else:
                    cells.append(("k", j1, j2))
                col += 2
            else:
                cells.append(("b", 8))
                col += 1
        lines.append(cells)
    return lines, specials


def format_hex_dump(data):
    """Format *data* as a plain-text hex dump.

    Layout follows the sector Hex Viewer: an offset column, 16 hex
    bytes per row, and an ASCII column with ``·`` for non-printables.
    """
    lines = []
    header = f"{'Offset':>10s}  "
    header += "".join(f"{i:02X} " for i in range(_BYTES_PER_ROW))
    header += " ASCII"
    lines.append(header)
    lines.append("─" * 78)
    for row_start in range(0, len(data), _BYTES_PER_ROW):
        row = data[row_start:row_start + _BYTES_PER_ROW]
        hex_part = "".join(f"{b:02X} " for b in row)
        hex_part += "   " * (_BYTES_PER_ROW - len(row))
        ascii_part = "".join(
            chr(b) if 0x20 <= b <= 0x7E else "·" for b in row)
        off_str = f"0x{row_start:08X}"
        lines.append(f"{off_str:>10s}  {hex_part} {ascii_part}")
    return "\n".join(lines)


# =============================================================================
# PC-98 font (pc98-legacy project)
# =============================================================================
#
# PC-98 font provenance
# ----------------------
# The PC-98 display mode renders glyphs from ``pc98font.bin``, the
# generated font of the pc98-legacy project (repository
# saitamanistan/qemu-pc98, directory roms/pc98bios/, produced by
# that project's makefont.py).  That font is an original clean-room
# creation of the pc98-legacy project: its glyphs were rasterised by
# the generator from open font sources (GNU Unifont, DejaVu Sans
# Mono, Droid Sans Fallback) and, for the ANK graphics range,
# synthesised geometrically by the generator script itself.  It
# contains no NEC ROM data or other third-party ROM material, which
# is why it is safe to use here and to carry upstream.
#
# Coverage of the font file (288,768 bytes): halfwidth ANK glyphs
# (16-row set), fullwidth glyphs for JIS rows 1–8 and 16–84, and the
# geometrically synthesised ANK graphics 0x80–0x9F.  JIS row 12
# (NEC ruled lines) and row 13 (NEC special characters) are blank in
# this font; the viewer does NOT fill those ranges from any other
# font.  In PC-98 font mode the all-light row-12 junctions are drawn
# from the font's own ANK graphics instead (they tile exactly), and
# the remaining row-12 / row-13 cells render blank.  Text mode is
# unaffected: it maps those codes to Unicode.

PC98_FONT_SIZE = 0x46800
_ANK16_BASE = 0x800          # 16-row ANK glyphs, 16 bytes each
_KANJI_BASE = 0x1800         # fullwidth glyphs, 32 bytes each
_KANJI_ROW_BYTES = 0x60 * 32
_KANJI_LAST_ROW = 0x7C       # rows stored: 0x21..0x7C


def find_pc98_font():
    """Locate ``pc98font.bin``; return its path or None.

    Search order: the ``PC98FONT`` environment variable, a copy next
    to this file, then the pc98-legacy checkouts in the user's home
    directory.  The file is located at runtime, not bundled, because
    it is generated by the pc98-legacy project.
    """
    candidates = []
    env = os.environ.get("PC98FONT")
    if env:
        candidates.append(env)
    candidates.append(os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "pc98font.bin"))
    home = os.path.expanduser("~")
    candidates.append(os.path.join(
        home, "qemu-pc98", "roms", "pc98bios", "pc98font.bin"))
    candidates.append(os.path.join(
        home, "qemu-pc98", "roms", "pc98bios-extended", "pc98font.bin"))
    for path in candidates:
        try:
            if os.path.getsize(path) == PC98_FONT_SIZE:
                return path
        except OSError:
            continue
    return None


def _stretch8(value):
    """Double each pixel of an 8-bit row horizontally (16-bit row)."""
    out = 0
    for x in range(8):
        if value & (0x80 >> x):
            out |= 0xC000 >> (2 * x)
    return out


class Pc98Font:
    """Read-only access to the glyph bitmaps in ``pc98font.bin``.

    Glyph layout (as written by the pc98-legacy generator): ANK
    16-row glyphs are 8 pixels wide, one byte per row, at
    ``0x800 + code * 16``.  Fullwidth glyphs are 16 pixels wide and
    stored per JIS row at ``0x1800 + (row - 0x21) * 0xC00`` with the
    slot ``cell - 0x20``; each glyph is 32 bytes — the 16 left-half
    row bytes followed by the 16 right-half row bytes.
    """

    def __init__(self, path):
        with open(path, "rb") as fh:
            self._data = fh.read()
        if len(self._data) != PC98_FONT_SIZE:
            raise ValueError(f"unexpected font size: {path}")

    def ank_rows(self, code):
        """16 rows of 8-bit ints for ANK glyph *code*."""
        off = _ANK16_BASE + code * 16
        return list(self._data[off:off + 16])

    def kanji_rows(self, jis_row, jis_cell):
        """16 rows of 16-bit ints for a fullwidth glyph (0 = blank)."""
        if not (0x21 <= jis_row <= _KANJI_LAST_ROW
                and 0x20 <= jis_cell <= 0x7F):
            return [0] * 16
        off = (_KANJI_BASE + (jis_row - 0x21) * _KANJI_ROW_BYTES
               + (jis_cell - 0x20) * 32)
        return [(self._data[off + y] << 8) | self._data[off + 16 + y]
                for y in range(16)]

    def rows_for(self, cell):
        """``(width_px, rows)`` for one display cell."""
        kind = cell[0]
        if kind == "a":
            return 8, self.ank_rows(cell[1])
        if kind == "e":
            return 16, [_stretch8(v) for v in self.ank_rows(cell[1])]
        if kind == "k":
            return 16, self.kanji_rows(cell[1], cell[2])
        return cell[1], [0] * 16


def _cell_width(cell):
    if cell[0] == "a":
        return 8
    if cell[0] == "b":
        return cell[1]
    return 16


# =============================================================================
# PC-98 font canvas
# =============================================================================

class Pc98Canvas(wx.ScrolledWindow):
    """Scrollable canvas that draws text with the pc98-legacy font.

    Each display cell's glyph bitmap is rendered once to a wx.Bitmap
    (black on white, SCALE screen pixels per font pixel) and cached;
    painting blits the bitmaps of the visible lines.
    """

    SCALE = 2

    def __init__(self, parent, font):
        super().__init__(parent)
        self._font = font
        self._lines = []
        self._bitmaps = {}
        self.SetBackgroundColour(wx.WHITE)
        self.SetScrollRate(8 * self.SCALE, 16 * self.SCALE)
        self.Bind(wx.EVT_PAINT, self._on_paint)

    def SetData(self, lines):
        self._lines = lines
        width = 0
        for cells in lines:
            width = max(width, sum(_cell_width(c) for c in cells))
        self.SetVirtualSize((max(width * self.SCALE, 1),
                             max(len(lines) * 16 * self.SCALE, 1)))
        self.Scroll(0, 0)
        self.Refresh()

    def _bitmap_for(self, cell):
        bmp = self._bitmaps.get(cell)
        if bmp is not None:
            return bmp
        width, rows = self._font.rows_for(cell)
        scale = self.SCALE
        bmp = wx.Bitmap(width * scale, 16 * scale)
        dc = wx.MemoryDC(bmp)
        dc.SetBackground(wx.WHITE_BRUSH)
        dc.Clear()
        dc.SetBrush(wx.BLACK_BRUSH)
        dc.SetPen(wx.TRANSPARENT_PEN)
        for y, bits in enumerate(rows):
            x = 0
            while x < width:
                if (bits >> (width - 1 - x)) & 1:
                    x0 = x
                    while x < width and (bits >> (width - 1 - x)) & 1:
                        x += 1
                    dc.DrawRectangle(x0 * scale, y * scale,
                                     (x - x0) * scale, scale)
                else:
                    x += 1
        dc.SelectObject(wx.NullBitmap)
        self._bitmaps[cell] = bmp
        return bmp

    def _on_paint(self, event):
        dc = wx.PaintDC(self)
        self.PrepareDC(dc)
        scale = self.SCALE
        view_x, view_y = self.CalcUnscrolledPosition(0, 0)
        client_w, client_h = self.GetClientSize()
        line_h = 16 * scale
        first = view_y // line_h
        last = min(len(self._lines), (view_y + client_h) // line_h + 1)
        for li in range(first, last):
            x = 0
            for cell in self._lines[li]:
                w = _cell_width(cell) * scale
                if cell[0] != "b" and x + w >= view_x \
                        and x <= view_x + client_w:
                    dc.DrawBitmap(self._bitmap_for(cell),
                                  x, li * line_h, False)
                x += w


# =============================================================================
# Viewer dialog
# =============================================================================

class FileViewerDialog(wx.Dialog):
    """Read-only viewer for one file from a disk image.

    *filename* is shown (with the file size) in the dialog title.
    *data* is the file's full contents; display is capped at
    :data:`MAX_VIEW_BYTES` with a note when truncated.
    """

    def __init__(self, parent, filename, data):
        self._total_size = len(data)
        self._truncated = len(data) > MAX_VIEW_BYTES
        self._data = data[:MAX_VIEW_BYTES]
        self._text_cache = None
        self._hex_cache = None
        self._pc98_cache = None
        self._encoding = ""

        self._font = None
        self._font_path = find_pc98_font()
        if self._font_path is not None:
            try:
                self._font = Pc98Font(self._font_path)
            except (OSError, ValueError):
                self._font = None
                self._font_path = None

        super().__init__(
            parent,
            title=f"{filename}  ({self._total_size:,} bytes)",
            size=(780, 560),
            style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.SetMinSize((480, 320))
        self._build_ui()

        if looks_like_text(self._data):
            if self._font is not None \
                    and count_pc98_specials(self._data) > 0:
                self.rb_pc98.SetValue(True)
            else:
                self.rb_text.SetValue(True)
        else:
            self.rb_hex.SetValue(True)
        self._render()
        self.CentreOnParent()

    # ── UI Construction ──────────────────────────────────────────────

    def _build_ui(self):
        sizer = wx.BoxSizer(wx.VERTICAL)

        # ── Mode toggle + info line ───────────────────────────────
        row = wx.BoxSizer(wx.HORIZONTAL)
        row.Add(wx.StaticText(self, label="View as:"),
                0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
        self.rb_text = wx.RadioButton(self, label="Text",
                                      style=wx.RB_GROUP)
        self.rb_pc98 = wx.RadioButton(self, label="PC-98")
        self.rb_hex = wx.RadioButton(self, label="Hex")
        self.rb_text.Bind(wx.EVT_RADIOBUTTON, self._on_mode_change)
        self.rb_pc98.Bind(wx.EVT_RADIOBUTTON, self._on_mode_change)
        self.rb_hex.Bind(wx.EVT_RADIOBUTTON, self._on_mode_change)
        if self._font is None:
            self.rb_pc98.Disable()
            self.rb_pc98.SetToolTip(
                "pc98font.bin (pc98-legacy project font) not found")
        row.Add(self.rb_text, 0,
                wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
        row.Add(self.rb_pc98, 0,
                wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 4)
        row.Add(self.rb_hex, 0, wx.ALIGN_CENTER_VERTICAL | wx.RIGHT, 12)
        self.info_label = wx.StaticText(self, label="")
        self.info_label.SetForegroundColour(wx.Colour(100, 100, 100))
        row.Add(self.info_label, 0, wx.ALIGN_CENTER_VERTICAL)
        sizer.Add(row, 0, wx.EXPAND | wx.ALL, 8)

        # ── Truncation note (only when the file was capped) ───────
        if self._truncated:
            note = wx.StaticText(
                self,
                label=f"⚠  Showing the first "
                      f"{MAX_VIEW_BYTES:,} bytes of "
                      f"{self._total_size:,} — "
                      f"the file was truncated for display.")
            note.SetForegroundColour(wx.Colour(160, 120, 0))
            sizer.Add(note, 0,
                      wx.EXPAND | wx.LEFT | wx.RIGHT | wx.BOTTOM, 8)

        # ── Content ───────────────────────────────────────────────
        mono = wx.Font(10, wx.FONTFAMILY_TELETYPE, wx.FONTSTYLE_NORMAL,
                       wx.FONTWEIGHT_NORMAL)
        self.text_ctrl = wx.TextCtrl(
            self,
            style=wx.TE_MULTILINE | wx.TE_READONLY | wx.TE_DONTWRAP
                  | wx.HSCROLL)
        self.text_ctrl.SetFont(mono)
        sizer.Add(self.text_ctrl, 1,
                  wx.EXPAND | wx.LEFT | wx.RIGHT, 8)

        self.pc98_canvas = None
        if self._font is not None:
            self.pc98_canvas = Pc98Canvas(self, self._font)
            sizer.Add(self.pc98_canvas, 1,
                      wx.EXPAND | wx.LEFT | wx.RIGHT, 8)
            self.pc98_canvas.Hide()

        # ── Close button ──────────────────────────────────────────
        btn_sizer = self.CreateStdDialogButtonSizer(wx.OK)
        ok_btn = self.FindWindowById(wx.ID_OK)
        if ok_btn is not None:
            ok_btn.SetLabel("Close")
            ok_btn.Bind(wx.EVT_BUTTON,
                        lambda e: self.EndModal(wx.ID_OK))
        sizer.Add(btn_sizer, 0, wx.EXPAND | wx.ALL, 8)

        self.SetSizer(sizer)

    # ── Rendering ────────────────────────────────────────────────────

    def _on_mode_change(self, event):
        self._render()

    def _render(self):
        if self.rb_pc98.GetValue() and self.pc98_canvas is not None:
            if self._pc98_cache is None:
                self._pc98_cache = parse_pc98_cells(self._data)
            lines, _specials = self._pc98_cache
            self.text_ctrl.Hide()
            self.pc98_canvas.Show()
            self.pc98_canvas.SetData(lines)
            self.info_label.SetLabel(
                "PC-98 · pc98font.bin (pc98-legacy project font)")
        elif self.rb_text.GetValue():
            if self.pc98_canvas is not None:
                self.pc98_canvas.Hide()
            self.text_ctrl.Show()
            if self._text_cache is None:
                self._text_cache, self._encoding = decode_text(self._data)
            self.text_ctrl.SetValue(self._text_cache or "(empty file)")
            self.info_label.SetLabel(f"Text · {self._encoding}")
            self.text_ctrl.SetInsertionPoint(0)
        else:
            if self.pc98_canvas is not None:
                self.pc98_canvas.Hide()
            self.text_ctrl.Show()
            if self._hex_cache is None:
                self._hex_cache = format_hex_dump(self._data)
            self.text_ctrl.SetValue(self._hex_cache or "(empty file)")
            self.info_label.SetLabel("Hex dump")
            self.text_ctrl.SetInsertionPoint(0)
        self.GetSizer().Layout()
