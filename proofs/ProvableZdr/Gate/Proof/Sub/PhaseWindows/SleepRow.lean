import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # The row from the fork's return to the launch sleep (`SleepWindow` positions)

PID 1 from the fork wrapper's RET 0x400216 under the CALL at 0x4037a5, through the fork's tests,
the three closes (close wrapper 0x400220 to 0x400234 under the CALLs 0x4037d9, 0x4037fd and
0x403821) and the EINTR loop with the sleep wrapper (0x400330 to 0x40034b under 0x403849). The
live set is the backward closure of the sleep's SYSCALL 0x400349 up to the anchor; the exits are
the fork's `js` 0x403a61 and `je` 0x404444, the closes' `js` 0x4057d3 and the loop's fall-through
0x403854. The row keeps no register: it is used for its `stay` clause (positions only). -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census
open Census.Prov Sub.Kept

def sleepRow : Row where
  anchors := [⟨0x400216, 0x400216, [0x4037a5]⟩]
  live := [⟨0x4037aa, 0x403852, []⟩, ⟨0x400220, 0x400234, [0x4037d9]⟩,
    ⟨0x400220, 0x400234, [0x4037fd]⟩, ⟨0x400220, 0x400234, [0x403821]⟩,
    ⟨0x400330, 0x40034b, [0x403849]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sleepRow_closed : sleepRow.closed = true := by kept_closed sleepRow

/-- `sleepRow_holds` at a state with source facts. -/
theorem sleepRow_holds_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    sleepRow.Holds h s :=
  Row.holds_regs_src sleepRow sleepRow_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv src

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
