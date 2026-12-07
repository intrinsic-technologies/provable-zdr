import ProvableZdr.Gate.Proof.Sub.GenModel.StoreWalk
import ProvableZdr.Gate.Proof.Sub.GenModel.TrapStep
import X86Proofs.Core.Oracle

/-!
# Store frames of the generated step

`SF.X86.Helpers.Step`: the generated step keeps the predicate `P.I` of the external state, for a
parameter `P : Store.Param σ`, given that every hook keeps it, that a write translation grants its
result (`Store.GrantLaw`) and that a store through a granted record of the store's byte count keeps
it (`Store.WriteLaw`). So no law is needed for a store through an arbitrary record.

The four definitions of the step that store to memory (`Linear_Mem_Write`, `Logical_Mem_Write`,
`Push_Stack`, `IN_STRING`) are proved as store sites (`StoreWalk.lean`); the walker proves the rest
and has no law for the store elsewhere, so there is no other store. `SF.X86.Instructions.Operations.FXSAVE`,
the save of the signal frame's FP area, is one of the step's theorems.

The matcher equations are those the trap walk generated (`TrapStep`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated

/-- The oracle read changes only the oracle. -/
theorem SF.X86.UNSPECIFIED {σ exception : Type} {size : Int} (P : Store.Param σ) :
    XFrame.SRel P.I Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) := by
  intro F a _ inv
  have run : (@_root_.X86.UNSPECIFIED σ exception size) a =
      if 0 ≤ size then (Except.ok (a.oracle.take size.toNat).1, { a with oracle := (a.oracle.take size.toNat).2 })
      else (Except.error X86.Runtime.Error.assertionFailed, a) :=
    X86Proofs.unspecified_run a size
  rw [run]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true]
    exact inv.mono (okF_none _ F)
  · simp only [h, ite_false]
    exact inv.mono (okF_none _ F)

end LinuxUserProofs.Generated

set_option Elab.async false

#gmpair_features lazy reader
#gmpair_matchers_of ProvableZdr.Gate.Proof.Sub.GenModel.TrapStep
#gmpair_store LinuxUserProofs.Generated.SF
#gmstore_site X86.Helpers.Linear_Mem_Write X86.Helpers.Logical_Mem_Write X86.Helpers.Push_Stack
  X86.Instructions.Operations.IN_STRING
#gmpair_fix X86.Helpers.Handle_Exception
#gmpair X86.Helpers.Step
#gmpair_frame_off
