import ProvableZdr.Gate.Proof.Sub.GenModel.Walk
import LinuxUser.Machine.InitialState
import LinuxUser.Machine.Profile
import X86Proofs.Core.Oracle

/-!
# Frames of the generated step's parts

`FP1.X86.Helpers.Fetch_And_Execute`: fetch and execution keep every control, including
`Concurrent_Exception.valid`, at the values of the profile's initial state (`P1`).
`FP2.X86.Helpers.Handle_Exception`: exception handling keeps every control except
`Concurrent_Exception.valid` at those values (`P2`).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace LinuxUserProofs.Generated.Frame

open LinuxUser LinuxUser.Machine X86

/-- The profile's initial processor. -/
def initState : KernelState := Machine.initialState Machine.Profile.platform {}

/-- The thread context the controls are read under. -/
def tmpl0 : ThreadContext := ThreadContext.capture initState

/-- The controls of the profile's initial processor, with `Concurrent_Exception.valid`. -/
def P1 : Param := { tmpl := tmpl0, withCE := true, c := ctl ⟨tmpl0, true, norm initState⟩ initState }

/-- The oracle read changes only the oracle, which no control includes. -/
theorem unspecified {σ exception : Type} {size : Int} (E : Param) :
    SRel E Flags.none Flags.none (@X86.UNSPECIFIED σ exception size) := by
  intro F a _ inv
  have run : (@X86.UNSPECIFIED σ exception size) a =
      if 0 ≤ size then (Except.ok (a.oracle.take size.toNat).1, { a with oracle := (a.oracle.take size.toNat).2 })
      else (Except.error X86.Runtime.Error.assertionFailed, a) :=
    X86Proofs.unspecified_run a size
  rw [run]
  by_cases h : 0 ≤ size
  · simp only [h, ite_true]
    exact inv.mono (okF_none _ F)
  · simp only [h, ite_false]
    exact inv.mono (okF_none _ F)

end LinuxUserProofs.Generated.Frame

namespace LinuxUserProofs.Generated

theorem FP1.X86.UNSPECIFIED {σ exception : Type} {size : Int} :
    Frame.SRel Frame.P1 Flags.none Flags.none (@_root_.X86.UNSPECIFIED σ exception size) :=
  Frame.unspecified _

end LinuxUserProofs.Generated

set_option Elab.async false

#gmpair_features lazy reader
#gmpair_frame LinuxUserProofs.Generated.Frame.P1 LinuxUserProofs.Generated.FP1
#gmpair_user X86.Instructions.MOV_CR_GPR64_CR LinuxUserProofs.Generated.movcr_user
#gmpair X86.Helpers.Fetch_And_Execute


#gmpair_frame_off
