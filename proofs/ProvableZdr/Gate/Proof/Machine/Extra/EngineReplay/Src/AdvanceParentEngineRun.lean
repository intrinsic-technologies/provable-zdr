import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ParentRunRegion

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser

/-- A child task pins PID 1 to the measured fork-to-wait region throughout its run. -/
theorem advanceParentEngineRun : AdvanceParentEngineRunSrc := by
  intro h s w i u es inv src current _ nonfree step
  obtain ⟨ref,_⟩ := Sub.GenModel.run_userExecution current step
  have active := Sub.GenModel.selected_of_userExecution ref
  obtain ⟨tid,t,child,found⟩ : ∃ tid t, tid ≠ pid1 ∧ s.external.task? tid = some t := by
    apply Classical.byContradiction
    intro none
    exact nonfree (fun tid t child found => (none ⟨tid,t,child,found⟩).elim)
  have out := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left child).symm
  have region := Sub.ChildReadEnds.ForkSlot.region inv src out found
  exact (parentInstructionOfRegion inv active region i).replay inv src active step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
