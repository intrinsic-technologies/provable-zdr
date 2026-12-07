import ProvableZdr.Gate.Proof.Sub.Kept.Closed

/-! The fork return row, the child-only control row and the measured syscall number. -/
namespace ProvableZdr.Gate.Proof.Sub.Kept
open Spec Spec.Gate LinuxUser CallSetup Census Census.Prov

/-- The fork wrapper's RET under the dispatcher's CALL at `0x4037a5`, and the TEST it returns to.
RAX is kept from the RET. -/
def forkRet : Row where
  anchors := [⟨0x400216, 0x400216, [0x4037a5]⟩]
  live := [⟨0x4037aa, 0x4037aa, []⟩]
  regs := [.rax]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem forkRet_closed : forkRet.closed = true := by kept_closed forkRet

/-- The child arm after `je 0x404444` at `0x4037b3`, with the child-only wrappers it calls. -/
def childArm : Row where
  anchors := [⟨0x4037b3, 0x4037b3, []⟩]
  live := [⟨0x404444, 0x4046b6, []⟩, ⟨0x405d3e, 0x405d46, []⟩, ⟨0x405d8b, 0x405d98, []⟩,
    ⟨0x405da9, 0x405dd6, []⟩, ⟨0x405df0, 0x405df5, []⟩,
    ⟨0x400180, 0x400192, [0x404467]⟩, ⟨0x400180, 0x400192, [0x40448a]⟩,
    ⟨0x400180, 0x400192, [0x4044ad]⟩, ⟨0x4002c0, 0x4002d0, [0x4044cd]⟩,
    ⟨0x4002a0, 0x4002b0, [0x4044ed]⟩, ⟨0x400120, 0x400138, [0x404520]⟩,
    ⟨0x400120, 0x400138, [0x404553]⟩, ⟨0x400120, 0x400138, [0x404586]⟩,
    ⟨0x400120, 0x400138, [0x4045bb]⟩, ⟨0x400120, 0x400138, [0x4045f0]⟩,
    ⟨0x400240, 0x400257, [0x4046ae]⟩, ⟨0x400160, 0x400170, [0x405dcd]⟩,
    ⟨0x4001a0, 0x4001b6, [0x405df0]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem childArm_closed : childArm.closed = true := by kept_closed childArm

theorem fork_row : Coverage.syscallRows.all (fun r => r.1 != 0x400214 || r.2 == 57) = true := by
  decide +kernel

end ProvableZdr.Gate.Proof.Sub.Kept
