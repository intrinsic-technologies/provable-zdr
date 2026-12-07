import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.BeforeForkCut
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive
import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- An accepted selected edge really has the child task at its source. The
reached process table rules out a pending idle notification. -/
theorem selectedTask {h w e tid} (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (pick : childSelected tid e = true) : ∃ t, e.before.external.task? tid = some t := by
  obtain ⟨s,d,u,es⟩ := e
  have mi := inv.machineInv
  obtain ⟨_,procs⟩ := mi.procs
  have clear : s.external.notifyingChild = none := procs.noNotification
  cases d with
  | run i =>
    exact QuietRest.current_task mi (beq_iff_eq.mp pick)
  | reply a =>
    have cur : s.external.current = some tid := by
      simpa [childSelected,clear] using pick
    exact QuietRest.current_task mi cur
  | schedule t =>
    cases beq_iff_eq.mp (show (t == tid) = true from pick)
    exact QuietRest.schedule_target mi step
  | resume t a =>
    cases beq_iff_eq.mp (show (t == tid) = true from pick)
    obtain ⟨_,_,_,_,_,_,_,found,_,_⟩ := (KernelFrame.resume mi step).trace
    exact ⟨_,found⟩
  | network _ _ | trigger _ | externalPipeEnd _ | reapExternal _ => cases pick

private theorem outOfTask {h s w tid t} (inv : Invariant installed h s w)
    (other : tid ≠ pid1) (has : s.external.task? tid = some t) : outstandingChild h = some tid := by
  have mem : tid ∈ s.external.tasks := by
    change s.external.tasks.get? tid = some t at has
    simpa using Option.isSome_of_eq_some has
  exact ((inv.endpoint.refined.lifetime.domain.task tid mem).resolve_left other).symm

/-- A later selected child edge witnesses the physical child task throughout
the intervening fork-free segment. -/
theorem taskInGap {h s w pre z mid next tail tid} (inv : Invariant installed h s w)
    (cut : h = pre ++ z :: (mid ++ next :: tail)) (other : tid ≠ pid1)
    (pick : childSelected tid next = true)
    (noFork : ∀ x ∈ z :: mid, ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) :
    ∃ t, z.before.external.task? tid = some t := by
  induction mid generalizing pre z with
  | nil =>
    have atNext : h = (pre ++ [z]) ++ next :: tail := by simpa using cut
    obtain ⟨_,_,source,after⟩ := cutInv inv cut
    obtain ⟨_,_,there,_⟩ := cutInv inv atNext
    have nextStep := (CallSetup.last_segment (e := next) (atNext ▸ inv.reached)).1
    obtain ⟨t,found⟩ := selectedTask there nextStep pick
    have same : z.after = next.before := by
      have path := (CallSetup.last_segment (e := z) (cut ▸ inv.reached)).2
      cases path; rfl
    have was := outOfTask after other (same ▸ found)
    have nf := noFork z List.mem_cons_self
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitLifetime
      ProvableZdr.Gate.Proof.Sub.ChildReadEnds.task_before_nonfork) source source.sourceFacts after
      ((privconst% ProvableZdr.Gate.Proof.ChildLifetime ProvableZdr.Gate.Proof.childAfter_kept)
        ((outstandingChild_snoc pre z).symm.trans was) (fun c n a b d f => (nf c n a b d f).elim)) was (same ▸ found) nf
  | cons x rest ih =>
    have shifted : h = (pre ++ [z]) ++ x :: (rest ++ next :: tail) := by simpa using cut
    obtain ⟨t,found⟩ := ih shifted (fun y hy => noFork y (List.mem_cons_of_mem _ hy))
    obtain ⟨_,_,source,after⟩ := cutInv inv cut
    have same : z.after = x.before := by
      have path := (CallSetup.last_segment (e := z) (cut ▸ inv.reached)).2
      cases path; rfl
    have was := outOfTask after other (same ▸ found)
    have nf := noFork z List.mem_cons_self
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkWaitLifetime
      ProvableZdr.Gate.Proof.Sub.ChildReadEnds.task_before_nonfork) source source.sourceFacts after
      ((privconst% ProvableZdr.Gate.Proof.ChildLifetime ProvableZdr.Gate.Proof.childAfter_kept)
        ((outstandingChild_snoc pre z).symm.trans was) (fun c n a b d f => (nf c n a b d f).elim)) was (same ▸ found) nf

/-- Each pre-wait turn has a concrete archived prefix with the child still
outstanding and present in the task table at that prefix. -/
theorem interleavingLive {h s w i q tid z} (inv : Invariant installed h s w)
    (active : Pid1OpenSites.Launch.Active h i q) (child : q.child = some tid)
    (turn : beforeChild (history h) q tid z) :
    ∃ pre tail v, h = pre ++ z :: tail ∧ Invariant installed pre z.before v ∧
      outstandingChild pre = some tid ∧ ∃ t, z.before.external.task? tid = some t := by
  obtain ⟨lo,_,fork,mem,c,call,pid,nr,res⟩ := (inv.endpoint.refined.attempts.processes i q active.2).child tid child
  have other : tid ≠ pid1 := by intro eq; have one : tid.val = 1 := congrArg Tid.val eq; omega
  obtain ⟨earlier,suffix,split⟩ := List.append_of_mem mem
  obtain ⟨l,mid,next,r,ss,pick⟩ := beforeChildAfterFork inv active child split call pid nr res turn
  obtain ⟨base,end_,hist,_,_,_⟩ := KfSigkill.site inv active.2 split call pid nr res (by omega)
  have quiet k (lt : k < h.length) := Proof.Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt lt)
  obtain ⟨_,_,_,noFork,_⟩ := Proof.Launch.attempt_fork_window installed (history h) inv.endpoint.monitor quiet
    active.2 split call pid nr res (by omega)
  let pre := (base ++ earlier) ++ fork :: l
  have cut : h = pre ++ z :: (mid ++ next :: (r ++ end_)) := by
    rw [ss] at hist
    simpa [pre,List.append_assoc] using hist
  have live := taskInGap inv cut other pick (fun x mem => noFork x (by
    rw [ss]; apply List.mem_append_right; change x ∈ (z :: mid) ++ next :: r
    exact List.mem_append_left _ mem))
  obtain ⟨_,_,source,_⟩ := cutInv inv cut
  obtain ⟨t,found⟩ := live
  exact ⟨_,_,_,cut,source,outOfTask source other found,t,found⟩

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
