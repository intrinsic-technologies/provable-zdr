import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotAnchors

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Kept MTruncate

private def headerIngressRow : Row where
  anchors := [Span.at 0x400b4b []]
  live := [Span.at 0x400b56 []]

set_option maxRecDepth 100000 in
private theorem headerIngress_closed : headerIngressRow.closed = true := by
  kept_closed headerIngressRow

set_option maxRecDepth 100000 in
/-- PID 1 reaches the header's active-byte store immediately after the boot
child-slot clear. A fork call cannot be pending anywhere between the two. -/
theorem noChild_headerIngress {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (atPc : s.RIP.toNat = 0x400b56) : outstandingChild h = none := by
  have holds := headerIngressRow.holds_regs_src headerIngress_closed
    (fun _ mem => by simp [headerIngressRow] at mem) rfl
    (fun _ mem => by simp [headerIngressRow] at mem) inv src
  obtain ⟨pre,e,v,rest,i,cut,before,run,on,anchor,_,_,stay,_⟩ :=
    holds _ (.inl (Control.activeContext sel.1 sel.2))
      ⟨Span.at 0x400b56 [], by simp [headerIngressRow], by exact Nat.le_of_eq atPc.symm,
        by exact Nat.le_of_eq atPc, List.nil_prefix⟩
  have pc : e.before.RIP = 0x400b4b := by
    rcases anchor with ⟨_,p,hp,lo,hi,_⟩ | ⟨p,hp,_⟩
    · simp [headerIngressRow] at hp
      subst p
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · simp [headerIngressRow] at hp
  have empty := bootSlotClear_at before (src_prefix src cut) on pc
  rw [cut,outstandingChild,List.foldl_append,show pre.foldl childAfter none = none from empty]
  apply SlotAnchors.outstanding_none
  intro x mem c call who number
  rcases List.mem_cons.mp mem with rfl | inside
  · rw [call_none_of_run run] at call
    contradiction
  obtain ⟨xs,ys,split⟩ := List.append_of_mem inside
  obtain ⟨task,entry,found,carry,nr,_,_⟩ := pid1_record_entry call who
  obtain ⟨q,_,ret,row,_⟩ := entry_row (src.prefixMachine x (by rw [cut,split]; simp)) found carry
  rw [←nr,number] at row
  have atFork : q = 0x400214 := BitVec.eq_of_toNat_eq (fork_row row)
  have issued : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400214 := by
    change (entry.returnPoint.rip - 2).toNat = _
    rw [ret,atFork]; decide
  exact SlotAnchors.off_rows (L := headerIngressRow.live ++ headerIngressRow.anchors) (by decide)
    issued (stay xs x ys split _ (.inr ⟨task,entry,found,carry,rfl⟩) (by rw [issued]; decide +kernel))

end ProvableZdr.Gate.Proof.Sub.ChildSetup
