import ProvableZdr.Gate.Proof.Sub.ForkEndSource.PreviousReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CryptoBridge CallSetup Census Census.Prov Pid1Prov
open Pid1FdSources Pid1FdSources.PipeSlots Pid1OpenSites Sub.Kept

def earlierPipe (late : Bool) : Launch.Pipe2Which := if late then .second else .first
def laterPipe (late : Bool) : Launch.Pipe2Which := if late then .third else .second

private def betweenPipes (late : Bool) : Row where
  anchors := [Span.at (pipeFall (earlierPipe late))]
  live := [Span.at (pipeCaller (laterPipe late)),⟨0x400100,0x400115,[pipeCaller (laterPipe late)]⟩]

/-- At the next pending allocation, recover the preceding successful reply. Its
pipe descriptions and monitor fields survive and its occupied ledger is still exact. -/
theorem previousAllocation {h s w} (late : Bool) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (pend : Launch.PendingPipe2 (laterPipe late).fildes (laterPipe late).retPC s) :
    ∃ pre e tail a, h = pre ++ e :: tail ∧ e.decision = .reply a ∧
      Launch.PendingPipe2 (earlierPipe late).fildes (earlierPipe late).retPC e.before ∧
      e.after.regValue .rax = 0 ∧ PrepKeeps (pre ++ [e]) h e.after s ∧
      pid1FdLedger h = pid1FdLedger (pre ++ [e]) := by
  obtain ⟨call,found,nr,buf,_⟩ := pend.call
  obtain ⟨issue,which,caller,other,_⟩ := pending_allocation inv src call nr
  obtain ⟨c,hit,_,addr,_⟩ := other.call
  cases Option.some.inj (hit.symm.trans found)
  have whichEq : which = laterPipe late := by
    have eq := buf.symm.trans addr
    cases late <;> cases which <;> first | rfl | contradiction
  subst which
  let row := betweenPipes late
  have here := here_pending call
  have live : ∃ p ∈ row.live, onSpan h (savedIssueContext call.entry) p :=
    ⟨⟨0x400100,0x400115,[pipeCaller (laterPipe late)]⟩,by simp [row,betweenPipes],
      by change 0x400100 ≤ _; rw [issue]; decide,Nat.le_of_eq issue,caller⟩
  have closed : row.closed = true := by cases late <;> decide +kernel
  obtain ⟨g,anchor,v,rest,j,split,prior,dec,sel,pos,_,_,stay,_⟩ :=
    row.holds_regs_src closed (fun _ no => by cases no) rfl (fun _ no => by cases no) inv src _ here live
  rcases pos with ⟨_,p,mem,on⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : anchor.before.RIP.toNat = pipeFall (earlierPipe late) := Nat.le_antisymm on.2.1 on.1
    have earlier := src_prefix src split
    have rip : anchor.before.RIP = BitVec.ofNat 64 (pipeFall (earlierPipe late)) := by
      apply BitVec.eq_of_toNat_eq
      cases late <;> exact ip
    have stage := stage_afterPrepSpill (prepInv_of_source prior earlier)
      (.inr ⟨_,⟨_,Control.activeContext sel.1 sel.2,rip⟩,
        by cases late <;> decide +kernel,by cases late <;> decide⟩)
    have keep := prepKeeps_from_anchor (r := row) inv src split sel ⟨_,List.mem_singleton_self _,on⟩
      stay here live stage (.inr (by cases late <;> decide +kernel)) (by cases late <;> decide +kernel)
    obtain ⟨pre,e,tail,a,f,cut,_,_,reply,prev,ok,pass,ledger⟩ :=
      replyAtFall (earlierPipe late) prior earlier sel ip
    exact ⟨pre,e,tail ++ anchor :: rest,a,by simp [split,cut],reply,prev,ok,pass.trans keep,
      (ledger_from_row (r := row) inv src split dec stay here live (by cases late <;> decide +kernel)).trans ledger⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildSetup
