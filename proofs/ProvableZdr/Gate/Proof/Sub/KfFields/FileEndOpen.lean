import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndArchive
import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Contracts.Cleanup.History

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- A live child at the recorded exec rules out every later PID-1 write to the
checkpoint. A changed EOF therefore identifies an actual model-open reply. -/
theorem file7_end_or_archived_open {h j w q run joint b req weights loaded}
    (inv : Invariant installed h j w) (mi : MachineInv j) (archive : ∀ e ∈ h, MachineInv e.before)
    (projection : childProjection (history h) q = some run) (started : run.jointStart = some joint)
    (child : run.tid ≠ pid1) (launch : runqLaunch gateElf b req weights run loaded) :
    fileEndFacts j.external 7 = (false, some weights.toList.length) ∨
      ∃ e ∈ h.drop (projectionExecIndex (history h) q run.tid + 1), ∃ answers c, e.decision = .reply answers ∧
        e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧ c.args.arg2.toNat ∈ [0x800c1,0x80201] ∧
        memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) ∧
        (fileEndFacts e.before.external 7).2 = some weights.toList.length ∧
        (fileEndFacts e.before.external 7).2 ≠ (fileEndFacts e.after.external 7).2 := by
  rcases file7_end_or_departing_reply inv mi archive projection started launch with good | ⟨e,mem,answers,action,writer,correct,change⟩
  · exact .inl good
  obtain ⟨c,call,owner,kind⟩ := writer
  rcases kind with ⟨nr,flags,path⟩ | ⟨nr,f,file,target⟩
  · exact .inr ⟨e,mem,answers,c,action,call,owner,nr,flags,path,correct,change⟩
  exfalso
  let n := projectionExecIndex (history h) q run.tid
  obtain ⟨exec,idx,did,_⟩ := exec_of_projection projection started
  have atIndex : h[n]? = some exec := idx
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  obtain ⟨before,after,split⟩ := List.append_of_mem mem
  have trace : h = ((h.take n ++ exec :: before) ++ e :: after) := by
    conv => lhs; rw [← List.take_append_drop n h,List.drop_eq_getElem_cons lt,eq,split]
    simp only [List.append_assoc,List.cons_append]
  obtain ⟨_,prior⟩ := inv.prefix n exec atIndex
  obtain ⟨_,success⟩ := Cleanup.archived_edge_successor (trace ▸ inv)
  have live : ∃ t, exec.before.external.task? run.tid = some t := by
    cases row : exec.before.external.task? run.tid with
    | some t => exact ⟨_,rfl⟩
    | none =>
      cases ea : exec.decision <;> simp [executed,ea,row] at did
  obtain ⟨t,row⟩ := live
  exact child (Files.model_writer_prefix_only_task prior success.endpoint.monitor call owner nr file target row)

end ProvableZdr.Gate.Proof.Sub.KfFields
