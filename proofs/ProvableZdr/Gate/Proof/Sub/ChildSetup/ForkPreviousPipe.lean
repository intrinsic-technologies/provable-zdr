import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPipeTest

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Pid1Prov Sub.Kept Pid1FdSources PipeSlots

private def earlierPipe (late : Bool) : Launch.Pipe2Which := if late then .second else .first
private def laterPipe (late : Bool) : Launch.Pipe2Which := if late then .third else .second

/-- Between consecutive allocations the only measured instructions are the
fall-through, the next CALL, and the next pipe wrapper up to its SYSCALL. -/
private def beforePipe (late : Bool) : Row where
  anchors := [Span.at (pipeFall (earlierPipe late))]
  live := [Span.at (pipeCaller (laterPipe late)), ⟨0x400100,0x400115,[pipeCaller (laterPipe late)]⟩]

set_option maxRecDepth 100000 in
theorem previousPipe_at_pending (late : Bool) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (pend : Launch.PendingPipe2 (laterPipe late).fildes (laterPipe late).retPC s) :
    ∃ pre e tail a f, h = pre ++ e :: tail ∧ (callStack pre).head? = some f ∧
      f.continuation = (earlierPipe late).retPC ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 (earlierPipe late).fildes (earlierPipe late).retPC e.before ∧
      e.after.regValue .rax = 0 ∧ PrepKeeps (pre ++ [e]) h e.after s := by
  obtain ⟨c,hit,nr,ptr,_⟩ := pend.call
  obtain ⟨pc,which,chain,actual,_⟩ := pending_allocation inv src c nr
  obtain ⟨c',hit',_,ptr',_⟩ := actual.call
  cases Option.some.inj (hit'.symm.trans hit)
  have eq := ptr.symm.trans ptr'
  have same : which = laterPipe late := by
    cases late <;> cases which <;> first | rfl | contradiction
  subst which
  have here := here_pending c
  have live : ∃ p ∈ (beforePipe late).live, onSpan h (savedIssueContext c.entry) p := by
    refine ⟨⟨0x400100,0x400115,[pipeCaller (laterPipe late)]⟩,by simp [beforePipe],?_,?_,chain⟩
    · change 0x400100 ≤ (savedIssueContext c.entry).RIP.toNat
      rw [pc]; decide
    · exact Nat.le_of_eq pc
  have closed : (beforePipe late).closed = true := by cases late <;> decide +kernel
  obtain ⟨g,x,v,body,j,cut,prior,_,sel,anchor,_,_,stay,_⟩ :=
    (beforePipe late).holds_regs_src closed (fun _ no => by cases no) rfl
      (fun _ no => by cases no) inv src _ here live
  rcases anchor with ⟨_,p,mem,pos⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : x.before.RIP.toNat = pipeFall (earlierPipe late) := Nat.le_antisymm pos.2.1 pos.1
    have earlier := src_prefix src cut
    have stage := stage_afterPrepSpill (prepInv_of_source prior earlier)
      (.inr ⟨x.before.RIP,⟨_,Control.activeContext sel.1 sel.2,rfl⟩,by rw [ip]; cases late <;> decide +kernel,
        by intro atEntry; rw [atEntry] at ip; cases late <;> contradiction⟩)
    have keep := prepKeeps_from_anchor (r := beforePipe late) inv src cut sel
      ⟨_,List.mem_singleton_self _,pos⟩ stay here live stage
      (.inr (by cases late <;> decide +kernel)) (by cases late <;> decide +kernel)
    obtain ⟨pre,e,tail,a,f,split,head,cont,dec,priorPend,zero,saved⟩ :=
      pipeReply_at_fall (earlierPipe late) prior earlier sel ip
    exact ⟨pre,e,tail ++ x :: body,a,f,by simp [cut,split],head,cont,dec,priorPend,zero,saved.trans keep⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildSetup
