import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.SaveCallsIssue
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCallsRbx
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLength

/-! # `PhaseSaveApart` from the output spill

`BodyLength.lean`'s premise: the kernel writes and crypto outputs of the calls PID 1 makes inside
`gate_phase` miss its saved-`%r14` slot `[0x447fe0, 0x447fe8)`.
* Copy-out: `CallsCarrier` carries the bounds of `SaveCallsIssue.lean` from each PID-1 `SYSCALL`
  to the pending and blocked entry. The operand facts are `SlotCalls.ioctlRbx` (proved) and
  `OutputSpill`, the same as for the child slot.
* Crypto outputs: `ChildSlot.slotCryptoApart_of` with the save slot. Every output lies in the
  phase frame below `0x447fd0`, at or above `0x4510c0`, or in the scalar CALL's frame.
So `bodyLength_le` and `scrubLength` hold from `OutputSpill` alone. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov
open SlotCalls (OutputSpill)

/-- The copy-out bounds for the save slot at every PID-1 `SYSCALL`. -/
theorem issueBounds (spill : OutputSpill) : CallsCarrier.IssueBounds phaseR14Slot.Q :=
  fun inv src on site step => saveBounds_at_issue ⟨SlotCalls.ioctlRbx, spill⟩ inv src on site step

/-- `PhaseSaveApart` from the output read's spill word. -/
theorem phaseSaveApart_of (spill : OutputSpill) : PhaseSaveApart := fun _ _ =>
  { pending := fun inv _ call _ =>
      CallsCarrier.pendingCall_q (issueBounds spill) inv inv.sourceFacts call
    blocked := fun inv _ _ _ _ found phase _ =>
      CallsCarrier.blocked_q (issueBounds spill) inv inv.sourceFacts found phase
    crypto := fun inv parts call _ a q =>
      saveCrypto_of Sub.Pid1Stack.cryptoOutputRegisters inv parts (past_of_inv inv) call a q }

end ProvableZdr.Gate.Proof.Sub.Kept.SaveCalls
