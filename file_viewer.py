"""
Simple read-only file viewer for files stored inside PC-98 disk images.

Shows one file's contents either as decoded text (Shift_JIS preferred,
matching the DOS era the images come from) or as a plain hex dump.
The Text/Hex choice is auto-detected and can be switched by the user.

Used from the Files page of pc98mount.py: the "View File…" button or
double-clicking a file in the tree opens :class:`FileViewerDialog`.
"""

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
# Pure helpers (no wx widgets — headless-testable)
# =============================================================================

def decode_text(data):
    """Decode *data* as text, preferring Shift_JIS.

    Returns ``(text, encoding_label)``.  Line endings are normalised
    to ``\\n`` and a single trailing DOS EOF marker (0x1A) is dropped.
    If strict decoding fails in both Shift_JIS and UTF-8, Shift_JIS
    with replacement characters is used as a last resort.
    """
    text = None
    label = None
    for enc in ("shift_jis", "utf-8"):
        try:
            text = data.decode(enc)
            label = enc
            break
        except UnicodeDecodeError:
            continue
    if text is None:
        text = data.decode("shift_jis", errors="replace")
        label = "shift_jis (lossy)"
    if text.endswith("\x1a"):
        text = text[:-1]
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    return text, label


def looks_like_text(data):
    """Heuristic: True if *data* is probably plain text.

    NUL bytes mark the data as binary, as does content that strictly
    decodes as neither Shift_JIS nor UTF-8, or stray control
    characters beyond the ones DOS text files legitimately contain.
    """
    if not data:
        return True
    if b"\x00" in data:
        return False
    text = None
    for enc in ("shift_jis", "utf-8"):
        try:
            text = data.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    if text is None:
        return False
    for ch in text:
        if (ord(ch) < 0x20 or ord(ch) == 0x7F) and ch not in _TEXT_CONTROLS:
            return False
    return True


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
    lines.append("\u2500" * 78)
    for row_start in range(0, len(data), _BYTES_PER_ROW):
        row = data[row_start:row_start + _BYTES_PER_ROW]
        hex_part = "".join(f"{b:02X} " for b in row)
        hex_part += "   " * (_BYTES_PER_ROW - len(row))
        ascii_part = "".join(
            chr(b) if 0x20 <= b <= 0x7E else "\u00b7" for b in row)
        off_str = f"0x{row_start:08X}"
        lines.append(f"{off_str:>10s}  {hex_part} {ascii_part}")
    return "\n".join(lines)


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
        self._encoding = ""

        super().__init__(
            parent,
            title=f"{filename}  ({self._total_size:,} bytes)",
            size=(780, 560),
            style=wx.DEFAULT_DIALOG_STYLE | wx.RESIZE_BORDER)
        self.SetMinSize((480, 320))
        self._build_ui()

        if looks_like_text(self._data):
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
        self.rb_hex = wx.RadioButton(self, label="Hex")
        self.rb_text.Bind(wx.EVT_RADIOBUTTON, self._on_mode_change)
        self.rb_hex.Bind(wx.EVT_RADIOBUTTON, self._on_mode_change)
        row.Add(self.rb_text, 0,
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
                label=f"\u26a0  Showing the first "
                      f"{MAX_VIEW_BYTES:,} bytes of "
                      f"{self._total_size:,} \u2014 "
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
        if self.rb_text.GetValue():
            if self._text_cache is None:
                self._text_cache, self._encoding = decode_text(self._data)
            self.text_ctrl.SetValue(self._text_cache or "(empty file)")
            self.info_label.SetLabel(f"Text \u00b7 {self._encoding}")
        else:
            if self._hex_cache is None:
                self._hex_cache = format_hex_dump(self._data)
            self.text_ctrl.SetValue(self._hex_cache or "(empty file)")
            self.info_label.SetLabel("Hex dump")
        self.text_ctrl.SetInsertionPoint(0)
