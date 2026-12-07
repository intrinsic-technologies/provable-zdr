import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpStep
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpDevices
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpExec
import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpIO
import ProvableZdr.Gate.Proof.Machine.Extra.JointFacts
import LinuxUserProofs.VM.SyscallCommon

/-! # No address space maps an ELF interpreter, across one accepted edge

`noInterpreter_step`, the step obligation of `InvariantExtra.noInterpreter`: every accepted step
keeps `Extra.NoInterpreter` (`noInterp_step`, the `SpaceValid*` case split on the space-content
edits). The boot image is the gate's static ELF (`Machine/Extra.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Interp
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Every accepted step keeps every address space free of an ELF interpreter. -/
theorem noInterp_step {h s w u d es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : NoInterp s.external) (step : Engine.step P s d = .next u es) : NoInterp u.external := by
  have mi := src.machine
  apply noInterp_step_of_handlers inv mi old _ step
  intro tid answers r call pending fork pause raw
  have listed := KernelFrame.pending_census mi call
  by_cases memory : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12]
  · exact ValidMap.dispatch inv mi old call memory raw
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,33,42,61,117,119,158,218,228,230,302,318]
  · exact ValidAdmin.dispatch mi old call admin raw
  by_cases devices : (Engine.syscallNumber call.entry.context).toNat ∈ [2,16,41,62,293]
  · exact ValidDevices.dispatch inv mi old call devices raw
  by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20]
  · exact ValidIO.dispatch mi old call io raw
  have terminal : (Engine.syscallNumber call.entry.context).toNat ∈ [34,57,59,231] :=
    (show ∀ n ∈ childReplyNumbers, n ∉ [9,10,11,12] → n ∉ [3,8,33,42,61,117,119,158,218,228,230,302,318] →
      n ∉ [2,16,41,62,293] → n ∉ [0,1,19,20] → n ∈ [34,57,59,231] by decide)
      _ listed memory admin devices io
  simp only [List.mem_cons,List.not_mem_nil,or_false] at terminal
  rcases terminal with n | n | n | n
  · exact (pause (BitVec.eq_of_toNat_eq n)).elim
  · exact (fork (BitVec.eq_of_toNat_eq n)).elim
  · exact ValidExec.dispatch inv src mi old call pending (BitVec.eq_of_toNat_eq n) raw
  · exact ValidGroup.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw

/-- The step obligation of `InvariantExtra.noInterpreter`. -/
theorem noInterpreter_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Extra.NoInterpreter s.external) (accepted : Engine.step P s d = .next u es) :
    Extra.NoInterpreter u.external :=
  interpreterMapped_false (noInterp_step inv src (of_interpreterMapped old) accepted)

end ProvableZdr.Gate.Proof.Sub.KfFields.Interp
