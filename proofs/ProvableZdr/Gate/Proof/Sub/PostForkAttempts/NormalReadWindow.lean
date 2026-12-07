import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkLoadCut
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReadCallers
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.NormalReadRow
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.InterleavingReader

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Sub.Kept Pid1OpenSites.Launch

private theorem forkFreeTail {h s w i q tid z} (inv : Invariant installed h s w)
    (active : Active h i q) (child : q.child = some tid) (turn : beforeChild (history h) q tid z) :
    ∃ pre tail, h = pre ++ z :: tail ∧ NoForkResult (z :: tail) := by
  obtain ⟨lo,_,fork,mem,c,call,pid,nr,res⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
  obtain ⟨early,suffix,split⟩ := List.append_of_mem mem
  obtain ⟨l,mid,next,r,where_,_⟩ := beforeChildAfterFork inv active child split call pid nr res turn
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,_,noFork,_⟩ := Proof.Launch.attempt_fork_window installed (history h) inv.endpoint.monitor quiet
    active.2 split call pid nr res (by omega)
  have finish := ((ReadParts.strictWindow_of_invariant inv).win.open_iff i q active.2).2 active.1
  have whole : h = h.take (q.beginAt + 1) ++ (early ++ fork :: suffix) := by
    rw [←split]; simp [attemptEdges,finish,List.take_of_length_le (Nat.le_succ h.length)]
  rw [where_] at whole
  refine ⟨(h.take (q.beginAt+1) ++ early) ++ fork :: l, _,by simpa [List.append_assoc] using whole,?_⟩
  exact fun x member => noFork x (where_ ▸ List.mem_append_right _ member)

/-- A pre-wait turn lies strictly after the fork instruction anchoring the
current read. Otherwise the saved fork must return again in the fork-free tail. -/
theorem normalWindowAt {h w e i q c n id bs run z ctx} (input : OutputInput h w e i q c n id bs)
    (proj : childProjection (history h) q = some run) (turn : beforeChild (history h) q run.tid z)
    (here : Here z.before ctx) (reach : ReleasePC.reached ctx.RIP.toNat = true) :
    ∃ p ∈ normalReadRow.live ++ normalReadRow.anchors, p.lo ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ p.hi := by
  have inv := input.invariant
  have active := input.cs.active
  have child := projectionTid proj
  obtain ⟨task,en,found,saved,num,_⟩ := pid1_call_entry input.cs.call input.cs.tid
  have zero := num.symm.trans input.nr
  have pc := issuePC_of_call inv found saved zero (pc := 0x4000ce) (by decide +kernel)
  obtain ⟨caller,normal,chain⟩ := forkedReadCaller inv active child found saved zero
  obtain ⟨p,a,_,rest,j,cut,_,dec,sel,anchor,_,_,stay,_⟩ := normalReadSince inv
    (.inr ⟨task,en,found,saved.imp_right Or.inl,rfl⟩) pc normal chain
  have ip : a.before.RIP = 0x40020f := by
    rcases anchor with ⟨_,sp,mem,lo,hi,_⟩ | ⟨_,absent,_⟩
    · cases List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · cases absent
  obtain ⟨front,tail,split,quiet⟩ := forkFreeTail inv active child turn
  have noLater (all_ : NoForkResult rest) := noLaterForkLoad inv cut all_ found saved zero dec sel ip
  rcases Nat.lt_trichotomy p.length front.length with lt | eq | gt
  · obtain ⟨mid,_,more⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
      ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) (cut.symm.trans split) lt
    obtain ⟨sp,mem,lo,hi,_⟩ := stay mid z tail more _ here reach
    exact ⟨sp,mem,lo,hi⟩
  · obtain ⟨_,same⟩ := (List.append_eq_append_iff_of_size_eq_left eq).mp (cut.symm.trans split)
    have tailEq := (List.cons.inj same).2
    exact (noLater (fun x hx => quiet x (List.mem_cons_of_mem _ (tailEq ▸ hx)))).elim
  · obtain ⟨mid,_,more⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ReaderKey
      ProvableZdr.Gate.Proof.Sub.PostForkAttempts.orderedCuts) (split.symm.trans cut) gt
    exact (noLater (fun x hx => quiet x (List.mem_cons_of_mem _ (more ▸
      List.mem_append_right _ (List.mem_cons_of_mem _ hx))))).elim

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
