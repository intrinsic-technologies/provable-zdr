import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndOpen
import ProvableZdr.Gate.Proof.Sub.KfFields.FileEndCreate

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- If the running checkpoint's end changes, the archived interval contains
a PID-1 truncating open of /m whose source still has exactly the launch size. -/
theorem file7_end_or_archived_truncate {h j w q run joint b req weights loaded}
    (inv : Invariant installed h j w) (mi : MachineInv j) (archive : ∀ e ∈ h, MachineInv e.before)
    (projection : childProjection (history h) q = some run) (started : run.jointStart = some joint)
    (child : run.tid ≠ pid1) (launch : runqLaunch gateElf b req weights run loaded) :
    fileEndFacts j.external 7 = (false, some weights.toList.length) ∨
      ∃ e ∈ h.drop (projectionExecIndex (history h) q run.tid + 1), ∃ answers c, e.decision = .reply answers ∧
        e.call = some c ∧ c.tid = pid1 ∧ c.nr = 2 ∧ c.args.arg2 = 0x80201 ∧
        memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) ∧
        (fileEndFacts e.before.external 7).2 = some weights.toList.length ∧
        (fileEndFacts e.before.external 7).2 ≠ (fileEndFacts e.after.external 7).2 := by
  rcases file7_end_or_archived_open inv mi archive projection started child launch with good |
    ⟨e,member,answers,c,act,call,owner,nr,flags,path,correct,changed⟩
  · exact .inl good
  simp only [List.mem_cons,List.not_mem_nil,or_false] at flags
  rcases flags with create | truncate
  · have mem : e ∈ h := List.mem_of_mem_drop member
    obtain ⟨n,pos⟩ := List.getElem?_of_mem mem
    obtain ⟨_,source⟩ := inv.prefix n e pos
    have step := reached_edge_step inv.reached mem
    obtain ⟨s,d,u,es⟩ := e
    change d = .reply answers at act
    subst d
    have known : ∃ sz ps, s.external.fileSystem.contents.get? 7 = some (.known sz ps) := by
      change (fileEndFacts s.external 7).2 = _ at correct
      cases was : s.external.fileSystem.contents.get? 7 with
      | none => simp only [fileEndFacts,was,Option.bind_none] at correct; contradiction
      | some f =>
        cases f with
        | unknown => simp only [fileEndFacts,was,Option.bind_some] at correct; contradiction
        | known sz ps => exact ⟨sz,ps,rfl⟩
    obtain ⟨sz,ps,was⟩ := known
    have same := file7_exclusive_reply source was step call owner nr (BitVec.eq_of_toNat_eq create)
    exact (changed (by change (fileEndFacts s.external 7).2 = (fileEndFacts u.external 7).2; simp only [fileEndFacts,was,same])).elim
  · exact .inr ⟨e,member,answers,c,act,call,owner,nr,BitVec.eq_of_toNat_eq truncate,path,correct,changed⟩

end ProvableZdr.Gate.Proof.Sub.KfFields
