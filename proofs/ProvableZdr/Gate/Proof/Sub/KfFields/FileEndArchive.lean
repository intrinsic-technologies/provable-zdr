import ProvableZdr.Gate.Proof.Sub.KfFields.FileEnd
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryStorage
import ProvableZdr.Gate.Contracts.Launch.ExecHistory

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- From the recorded exec, a size change must be a PID-1 writer reply at an
index strictly after the observed joint start. The actual retry preserves the VFS. -/
theorem file7_end_or_departing_reply {h j w q run joint b req weights loaded}
    (inv : Invariant installed h j w) (mi : MachineInv j) (archive : ∀ e ∈ h, MachineInv e.before)
    (projection : childProjection (history h) q = some run) (started : run.jointStart = some joint)
    (launch : runqLaunch gateElf b req weights run loaded) :
    fileEndFacts j.external 7 = (false, some weights.toList.length) ∨
      ∃ e ∈ h.drop (projectionExecIndex (history h) q run.tid + 1), ∃ answers, e.decision = .reply answers ∧
        ModelWriter e ∧ (fileEndFacts e.before.external 7).2 = some weights.toList.length ∧
        (fileEndFacts e.before.external 7).2 ≠ (fileEndFacts e.after.external 7).2 := by
  let n := projectionExecIndex (history h) q run.tid
  obtain ⟨exec,atExec,_,jointAt⟩ := exec_of_projection projection started
  have atIndex : h[n]? = some exec := atExec
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  have split : h = h.take n ++ exec :: h.drop (n+1) := by
    conv => lhs; rw [← List.take_append_drop n h, List.drop_eq_getElem_cons lt,eq]
  have path := (CallSetup.last_segment (split ▸ inv.reached)).2
  rw [jointAt] at path
  have inSuffix {e} (member : e ∈ h.drop (n+1)) : e ∈ h := List.mem_of_mem_drop member
  rcases file7_end_or_departing_writer launch started path (fun e member => (inv.edges e (inSuffix member)).files)
    mi.file7 with done_ | ⟨e,member,wrote,correct,changed⟩
  · exact .inl done_
  right
  refine ⟨e,member,?_⟩
  have atHistory := inSuffix member
  have step := reached_edge_step inv.reached atHistory
  obtain ⟨pre,rest,hist⟩ := List.append_of_mem atHistory
  have pos : h[pre.length]? = some e := by rw [hist]; simp
  obtain ⟨_,src⟩ := inv.prefix pre.length e pos
  obtain ⟨s,d,u,es⟩ := e
  have ⟨c,call,rest'⟩ := wrote
  cases d <;> try contradiction
  case reply ans => exact ⟨ans,rfl,wrote,correct,changed⟩
  case resume tid ans =>
    have fs : u.external.fileSystem = s.external.fileSystem := (file7_retry_storage src (archive _ atHistory) step).1
    exact False.elim (changed (by simp only [fileEndFacts,fs]))

end ProvableZdr.Gate.Proof.Sub.KfFields
