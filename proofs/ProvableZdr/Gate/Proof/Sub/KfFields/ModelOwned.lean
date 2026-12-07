import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedStep
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedDevices
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedExec
import ProvableZdr.Gate.Proof.Sub.KfFields.ModelOwnedIO

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Every accepted step keeps each resident model mapping in space zero or in the
address space of a live non-init task. The induction supplies the source ownership. -/
theorem modelOwned_step {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : ModelMappingOwned s.external) (step : Engine.step P s d = .next u es) : ModelMappingOwned u.external := by
  apply modelOwned_step_of_handlers inv mi old _ step
  intro tid answers r call _ fork pause raw
  have listed := KernelFrame.pending_census mi call
  by_cases memory : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12]
  · exact MapCall.dispatch inv mi old call memory raw
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,33,42,61,117,119,158,218,228,230,302,318]
  · exact OwnedAdmin.dispatch mi old call admin raw
  by_cases devices : (Engine.syscallNumber call.entry.context).toNat ∈ [2,16,41,62,293]
  · exact OwnedDevices.dispatch inv mi old call devices raw
  by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20]
  · exact OwnedIO.dispatch mi old call io raw
  have terminal : (Engine.syscallNumber call.entry.context).toNat ∈ [34,57,59,231] :=
    (show ∀ n ∈ childReplyNumbers, n ∉ [9,10,11,12] → n ∉ [3,8,33,42,61,117,119,158,218,228,230,302,318] →
      n ∉ [2,16,41,62,293] → n ∉ [0,1,19,20] → n ∈ [34,57,59,231] by decide)
      _ listed memory admin devices io
  simp only [List.mem_cons,List.not_mem_nil,or_false] at terminal
  rcases terminal with n | n | n | n
  · exact (pause (BitVec.eq_of_toNat_eq n)).elim
  · exact (fork (BitVec.eq_of_toNat_eq n)).elim
  · exact OwnedExec.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw
  · exact OwnedGroup.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw

end ProvableZdr.Gate.Proof.Sub.KfFields
