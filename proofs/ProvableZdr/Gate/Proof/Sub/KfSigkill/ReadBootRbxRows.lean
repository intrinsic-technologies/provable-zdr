import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! # RBX and its saved stack word on the boot path

The caller sets RBX to the header buffer at 0x400a32. Both calls to connect and the
heartbeat call save it at the same depth. The byte read by heartbeat is immediately
below that saved word. -/

namespace ProvableZdr.Gate.Proof.KfSigkill.ReadBootRbx
open Sub.Kept

def registerRow : Row where
  anchors := [Span.at 0x400a32, Span.at 0x400559, Span.at 0x4005d8, Span.at 0x4005e2]
  live := [⟨0x400a37, 0x400b56, []⟩,
    ⟨0x4000c0, 0x4000d0, [0x400a4b]⟩, ⟨0x400220, 0x400234, [0x400a6c]⟩,
    ⟨0x4002e0, 0x400308, [0x400a7a]⟩, ⟨0x400390, 0x4003a8, [0x400a88]⟩,
    ⟨0x400510, 0x400511, []⟩, ⟨0x40055a, 0x40055b, []⟩,
    ⟨0x400560, 0x400562, []⟩, ⟨0x4005d9, 0x4005db, []⟩, ⟨0x4005e3, 0x4005e5, []⟩]
  regs := [.rbx]

def savedRow : Row where
  anchors := [Span.at 0x400511, Span.at 0x400562]
  live := [⟨0x400512, 0x400559, []⟩, ⟨0x400563, 0x4005d8, []⟩,
    ⟨0x4005dc, 0x4005e2, []⟩, ⟨0x4001c0, 0x4001dc, [0x400518]⟩,
    ⟨0x4001e0, 0x4001f5, [0x400542]⟩, ⟨0x400160, 0x400170, [0x40057f]⟩,
    ⟨0x4000c0, 0x4000d0, [0x4005ab]⟩, ⟨0x400220, 0x400234, [0x4005cb]⟩]
  bytes := [(0x44bf88, 0x44bf90)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem register_closed : registerRow.closed = true := by kept_closed registerRow

theorem saved_closed : savedRow.closed = true := by kept_closed savedRow

end ProvableZdr.Gate.Proof.KfSigkill.ReadBootRbx
