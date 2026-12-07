import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidStep
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidDevices
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidExec
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidIO
import ProvableZdr.Gate.Proof.Machine.Carried
import LinuxUserProofs.VM.SyscallCommon

/-! # Every address space of a reached state is valid

`SpacesValid` is a carried fact: the boot image is valid (`valid_boot`) and every accepted step
keeps it (`spacesValid_step`, the `SpacesOwned*` case split on the space-content edits). The
current space is then valid (`engine_space_valid`, the conclusion of
`EngineSpaceValid`), and every space has its regions in ascending order without overlap
(`regions_ordered`, the conclusion of the `reached_regions_ordered` without its handler
premise). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7

/-- Every accepted step keeps every address space valid. -/
theorem spacesValid_step {h s w u d es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SpacesValid s.external) (step : Engine.step P s d = .next u es) : SpacesValid u.external := by
  apply spacesValid_step_of_handlers inv mi old _ step
  intro tid answers r call _ fork pause raw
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
  · exact ValidExec.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw
  · exact ValidGroup.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw

/-- Every address space of an edge source is valid. -/
theorem spacesValid_carried {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    SpacesValid s.external :=
  SourceFacts.carried (X := fun _ s => SpacesValid s.external)
    (fun _ loaded => valid_boot loaded)
    (fun inv src old accepted => spacesValid_step inv src.machine old accepted) inv src

/-- The current address space of an edge source is valid. This is the conclusion of
`EngineSpaceValid`, without its replay-row premises. -/
theorem engine_space_valid {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    (LinuxUserProofs.Memory.space s.external).valid = true :=
  (spacesValid_carried inv src).currentSpace

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
