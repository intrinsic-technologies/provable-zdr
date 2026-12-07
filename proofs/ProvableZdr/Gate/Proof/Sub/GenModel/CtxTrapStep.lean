import ProvableZdr.Gate.Proof.Sub.GenModel.CtxApply
import ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep
import ProvableZdr.Gate.Proof.Sub.GenModel.StepSplit
import ProvableZdr.Gate.Proof.Sub.GenModel.HeFrame
import X86Proofs.Core.Oracle

/-!
# Trap frames of the step's parts, with page-fault deliveries only (`TT`)

For `TrapContextReady`. The trap frames of `TrapRules.lean` (`Trap.SRel E`), where the walker lets
a delivery trap the task only where it may deliver a page fault (`Ctx.trapDeliverT`): with `E`
"the task is trapped on a page fault", a part that delivers no page fault keeps the task off such a
trap. The parts are `Fetch_And_Execute`, the rest of the `try` (`stepAfter`), the trace
(`stepEnd`), the parts of exception handling (`hePre`, `heEnd`, and `heTail` at another vector) and
the rest of the step's handler (`shTail`, `takenTail`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated

/-- The oracle read changes only the oracle. -/
theorem TT.X86.UNSPECIFIED {σ exception : Type} {size : Int} (E : σ → Prop) :
    Trap.SRel E Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) := by
  intro F a _ inv
  have run : (@_root_.X86.UNSPECIFIED σ exception size) a =
      if 0 ≤ size then (Except.ok (a.oracle.take size.toNat).1, { a with oracle := (a.oracle.take size.toNat).2 })
      else (Except.error X86.Runtime.Error.assertionFailed, a) :=
    X86Proofs.unspecified_run a size
  rw [run]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true]
    exact inv.of_user Trap.union_user
  · simp only [h, ite_false]
    exact inv.of_user Trap.union_user

end LinuxUserProofs.Generated

namespace LinuxUserProofs.Generated.StepSplit
open X86 X86.Runtime X86.Helpers

/-- The step's handler after `Handle_Exception` (`stepHandler` on an exception record). -/
def shTail {σ : Type} (last_instruction_sets_MOV_SS_blocking : Bool) :
    Runtime.PartialSpecM Exception (State σ) Unit := do
  Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
  modify ({ · with Repeat_String_Operation := false })
  modify ({ · with Repeat_String_RF_Pending := false })
  modify ({ · with «MSRLIST::In_Process» := false })
  if last_instruction_sets_MOV_SS_blocking then
    Runtime.liftTotal (Clear_Debug_Traps)

/-- The step's handler on a taken exception. -/
def takenTail {σ : Type} : Runtime.PartialSpecM Exception (State σ) Unit := do
  Runtime.liftTotal (Event_Blocked.setMOVSS_BLOCKING false)
  modify ({ · with Repeat_String_Operation := false })
  modify ({ · with Repeat_String_RF_Pending := false })
  modify ({ · with «MSRLIST::In_Process» := false })

end LinuxUserProofs.Generated.StepSplit

set_option Elab.async false

#gmctx_features lazy reader
#gmctx_matchers_of ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep
#gmctx_trap LinuxUserProofs.Generated.TT
#gmctx LinuxUserProofs.Generated.StepSplit.stepAfter
#gmctx LinuxUserProofs.Generated.StepSplit.stepEnd
#gmctx LinuxUserProofs.Generated.HeSplit.hePre
#gmctx LinuxUserProofs.Generated.HeSplit.heEnd
#gmctx_npf LinuxUserProofs.Generated.HeSplit.heTail
#gmctx LinuxUserProofs.Generated.StepSplit.shTail
#gmctx LinuxUserProofs.Generated.StepSplit.takenTail
#gmctx X86.Helpers.Fetch_And_Execute
#gmctx_frame_off
