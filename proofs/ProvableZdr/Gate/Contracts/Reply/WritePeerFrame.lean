import ProvableZdr.Gate.Contracts.Reply.WriteFrameLive
import ProvableZdr.Gate.Contracts.CallSetup.VisibleChild
import ProvableZdr.Gate.Contracts.CallSetup.WrapperIssueFrame
import ProvableZdr.Gate.Contracts.CallSetup.ReverseCensus
import ProvableZdr.Gate.Contracts.Coverage.ChildFrame

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs.Bridge X86 X86Proofs
open Proof.CallSetup

/-- Reconstruct the live write CALL and the two source invariants at a concurrent prologue edge. -/
theorem write_peers_of_frame
    (child : ∀ {h w} {e : Edge} {ctx pre} {s : KernelState} {v i u}, Invariant installed pre s v → Control.selected s →
      gateCallLength s.RIP.toNat = some 5 → relativeBranchAt s.RIP.toNat = some writePrelude.entry →
      Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
      outstandingChild h ≠ none → Control.scrubContext e.before = some ctx →
      (⟨⟨s,.run i,u,[]⟩,5⟩ : CallFrame) ∈ callStack h → WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e)
    {pre w} {issue : Edge} (source : Invariant installed pre issue.before w) :
    ConcurrentWrapperPeers writePrelude pre := by
  intro pre' s i u body split sel call direct target trace visible outstanding e mem quiet
  subst split
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem mem
  obtain ⟨_,ctx,found,_⟩ := visible e (by simp)
  have source' : Invariant installed ((pre' ++ (⟨s,.run i,u,[]⟩ : Edge) :: xs) ++ e :: ys) issue.before w := by
    simpa using source
  obtain ⟨cursor,arch⟩ := source'.prefix (pre' ++ (⟨s,.run i,u,[]⟩ : Edge) :: xs).length e (by simp)
  have atE : Invariant installed (pre' ++ (⟨s,.run i,u,[]⟩ : Edge) :: xs) e.before cursor := by
    simpa only [List.take_left] using arch
  have stepE := (last_segment (e := e) source'.reached).1
  have vis : ∀ x ∈ (⟨s,.run i,u,[]⟩ : Edge) :: xs, ∃ pc, parentAt x.before pc := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · exact ⟨_,_,Control.activeContext sel.1 sel.2,rfl⟩
    · exact visible x (by simp [later])
  have still : outstandingChild (pre' ++ (⟨s,.run i,u,[]⟩ : Edge) :: xs) ≠ none := by
    rw [outstanding_visible_suffix vis]
    exact outstanding
  let push : Edge := ⟨s,.run i,u,[]⟩
  obtain ⟨v,earlier⟩ := atE.prefix pre'.length push (by simp [push])
  have atPush : Invariant installed pre' s v := by simpa [push] using earlier
  apply child atPush sel direct target atE stepE still found _ quiet
  apply write_frame_live sel call direct
  intro parent pc member recorded
  rw [← trace]
  exact List.mem_filterMap.mpr ⟨parent, List.mem_append_left _ member, recorded⟩

end ProvableZdr.Gate.Contracts.Reply
