import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv

/-! # Register origins in the attestation draw loop

At the loop head the last instruction that entered it is either the initial NOP or
the conditional jump after the decrement. Within an iteration the head's R15
survives the getrandom wrapper, both crypto calls and the three copies. The
acceptance byte comes from either the failed scalar check or the public-key check.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Crypto
open Spec Spec.Gate LinuxUser Sub.Kept

def headEntryRow : Row where
  anchors := [Span.at 0x401447, Span.at 0x401dba]
  live := [Span.at 0x401450]
  regs := [.r15]

def iterationBudgetRow : Row where
  anchors := [Span.at 0x401450]
  live := [⟨0x401453, 0x401db1, []⟩, ⟨0x400140, 0x400157, [0x401453]⟩,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.r15]

def acceptFlagRow : Row where
  anchors := [Span.at 0x401931, Span.at 0x4017dd]
  live := [⟨0x401934, 0x401db7, []⟩, Span.at 0x4017e0, Span.at 0x402d20,
    ⟨0x4067f0, 0x40681e, [0x40194a]⟩, ⟨0x4067f0, 0x40681e, [0x401bed]⟩,
    ⟨0x4067f0, 0x40681e, [0x401c08]⟩]
  regs := [.r14]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem headEntry_closed : headEntryRow.closed = true := by kept_closed headEntryRow
theorem iterationBudget_closed : iterationBudgetRow.closed = true := by kept_closed iterationBudgetRow
theorem acceptFlag_closed : acceptFlagRow.closed = true := by kept_closed acceptFlagRow

theorem headEntry_holds {h s w} (inv : Invariant installed h s w) : headEntryRow.Holds h s :=
  Row.holds_regs _ headEntry_closed (by simp [headEntryRow]) rfl (by simp [headEntryRow]) inv

theorem iterationBudget_holds {h s w} (inv : Invariant installed h s w) : iterationBudgetRow.Holds h s :=
  Row.holds_regs _ iterationBudget_closed (by simp [iterationBudgetRow]) rfl
    (by simp [iterationBudgetRow]) inv

theorem acceptFlag_holds {h s w} (inv : Invariant installed h s w) : acceptFlagRow.Holds h s :=
  Row.holds_regs _ acceptFlag_closed (by simp [acceptFlagRow]) rfl (by simp [acceptFlagRow]) inv

end ProvableZdr.Gate.Proof.Sub.Pid1Crypto
