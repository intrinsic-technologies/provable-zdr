import ProvableZdr.Gate.Proof.Sub.GenModel.CtxApply
import ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep

/-!
# Fetch and execution raise page faults only in user mode with a clean thread context (`CP1`)

`CP1.X86.Helpers.Fetch_And_Execute`: from a state with the profile's controls (`P1`), fetch and
execution keep those controls, and whenever they raise a page fault the state is in user mode with
no pending event and a clean thread context (`Ctx.User`): a flat 64-bit code segment, TF clear,
no interrupt shadow and no debug-trap latch. The hooks (translation, delivery, physical memory,
unimplemented features) are hypotheses, discharged for the profile separately; delivery is assumed
only from user mode and must keep it.

The breakpoint checks are no-ops under `P1`'s `DR7` and `CR4.DE` (`#gmctx_noop`), `Current_Mode`
is IA-32e mode under `P1` (`#gmctx_const`), and `MOV CR` faults in user mode (`#gmctx_user`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated

theorem CP1.X86.UNSPECIFIED {σ exception : Type} {size : Int} :
    Ctx.SRel Frame.P1 Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) := by
  intro F a _ inv
  have run : (@_root_.X86.UNSPECIFIED σ exception size) a =
      if 0 ≤ size then (Except.ok (a.oracle.take size.toNat).1, { a with oracle := (a.oracle.take size.toNat).2 })
      else (Except.error X86.Runtime.Error.assertionFailed, a) :=
    X86Proofs.unspecified_run a size
  rw [run]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true]
    exact ⟨inv.mono (Ctx.okE_none _ F), Ctx.raised_ok _ _⟩
  · simp only [h, ite_false]
    exact ⟨inv.mono (Ctx.okE_none _ F), Ctx.raised_nr rfl a⟩

end LinuxUserProofs.Generated

set_option Elab.async false

#gmctx_features lazy reader
#gmctx_matchers_of ProvableZdr.Gate.Proof.Sub.GenModel.FrameStep
#gmctx_frame LinuxUserProofs.Generated.Frame.P1 LinuxUserProofs.Generated.CP1
#gmctx_noop X86.Helpers.Check_Data_Read_Breakpoint
#gmctx_noop X86.Helpers.Check_Data_Write_Breakpoint
#gmctx_noop X86.Helpers.Check_IO_Breakpoint
#gmctx_const X86.Helpers.Current_Mode X86.Helpers.Execution_Mode.IA32e_Mode
#gmctx_user X86.Instructions.MOV_CR_GPR64_CR LinuxUserProofs.Generated.movcr_user
#gmctx X86.Helpers.Fetch_And_Execute

#gmctx_frame_off
