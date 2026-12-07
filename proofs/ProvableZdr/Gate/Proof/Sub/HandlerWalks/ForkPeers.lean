import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkStorage

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Fork preserves every peer task and process other than the child identified by its
return value. A negative result consequently preserves all those rows. -/
theorem fork_peer_rows {h s w d u es c n} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (seen : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (value : c.result = some n) :
    (∀ t : Tid, t ≠ pid1 → n ≠ Int.ofNat t.val → u.external.task? t = s.external.task? t) ∧
    (∀ p : ProcessId, n ≠ Int.ofNat p.val → u.external.process? p = s.external.process? p) := by
  rcases fork_observation_origin seen who nr with ⟨a,dec,ref,pending,number⟩ | ⟨_,_,_,_,_,found,phase,number⟩
  case inr => exact (mi.pid1Ctx.blocked_number found phase number).elim
  change d = .reply a at dec
  subst d
  have number' : Engine.syscallNumber ref.entry.context = 57 := BitVec.eq_of_toNat_eq number
  obtain ⟨r,dispatch,done_⟩ := launch_reply_dispatch inv pending step
  obtain ⟨_,outcome⟩ := KernelFrame.fork_image_result mi ref number' dispatch
  have quiet (t) (row : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false := by
    -- The fork settles only PID 1's `PF_NPROC_EXCEEDED` flag; its signal and rseq fields are kept.
    obtain ⟨t0,was,same⟩ := forkSettled_found (KernelFrame.ForkOutcome.parent outcome) row
    have quiet := inv.endpoint.pid1Quiet.not_pending was
    have notify := (mi.pid1.settled _ was).notify
    exact ⟨(congrArg Task.signalPending same).trans quiet,(congrArg Task.rseqNotify same).trans notify⟩
  have finish {v} (ret : r.outcome = .returns v) :
      (∃ parent, u.external = r.kernel.setTask pid1 parent) ∧ v.toInt = n := by
    obtain ⟨p,returned⟩ := Contracts.Attempt.complete_returns ret quiet done_
    have live : u.external.task? pid1 = some {p.task with phase := .user} := by simp [returned,Engine.resumeSyscall,task?_setTask]
    have user : (u.external.task? pid1).map Task.phase = some .user := by simp [live]
    have rax : (Machine.ThreadContext.capture u).get .rax = v := by
      rw [returned]; exact Contracts.Attempt.complete_rax _ _
    have obs := Cleanup.observed_completed_result seen (who ▸ user) rax
    exact ⟨⟨{p.task with phase := .user},by rw [returned]; rfl⟩,Option.some.inj (obs.symm.trans value)⟩
  cases outcome with
  | refused same reason =>
    obtain ⟨err,ret⟩ := reason
    obtain ⟨⟨parent,post⟩,_⟩ := finish ret
    constructor
    · intro t peer _
      rw [post,same,task?_setTask,ite_eq_right (Ne.symm peer)]
    · intro p _
      rw [post,same]; rfl
  | @made id parent proc sp ft child group _ _ _ born _ hi ret =>
    obtain ⟨⟨_,post⟩,signed⟩ := finish ret
    unfold pidMaxLimit at hi
    rw [← BitVec.ofInt_natCast,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)] at signed
    constructor
    · intro t peer other
      have diff : (⟨id⟩ : Tid) ≠ t := fun eq => other (signed.symm.trans (congrArg (fun x : Tid => Int.ofNat x.val) eq))
      rw [post,task?_setTask,ite_eq_right (Ne.symm peer)]
      exact born.task?_other ref.selected diff (Ne.symm peer)
    · intro p other
      have diff : (Tid.mk id).toProcessId ≠ p := fun eq => other (signed.symm.trans (congrArg (fun x : ProcessId => Int.ofNat x.val) eq))
      rw [post]
      change r.kernel.process? p = _
      simp only [KernelData.process?,born.groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert]
      split
      · rename_i eq
        exact (diff (Std.LawfulEqCmp.eq_of_compare eq)).elim
      · rfl

theorem fork_insertions {h s w d u es c} {tid : Tid} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (res : c.result = some (Int.ofNat tid.val)) :
    (∀ t, t ≠ tid → t ≠ pid1 → u.external.task? t = s.external.task? t) ∧
    ∀ p, p ≠ tid.toProcessId → u.external.process? p = s.external.process? p := by
  obtain ⟨tasks,groups⟩ := fork_peer_rows inv mi step call who nr res
  constructor
  · intro t other peer
    exact tasks t peer (fun e => other (congrArg Tid.mk (Int.ofNat_inj.mp e).symm))
  · intro p other
    exact groups p (fun e => other (congrArg ProcessId.mk (Int.ofNat_inj.mp e).symm))

theorem fork_failure {h s w d u es c n} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (who : c.tid = pid1) (nr : c.nr = 57) (res : c.result = some n) (neg : n < 0) :
    (∀ t, t ≠ pid1 → u.external.task? t = s.external.task? t) ∧
    ∀ p, u.external.process? p = s.external.process? p := by
  obtain ⟨tasks,groups⟩ := fork_peer_rows inv mi step call who nr res
  exact ⟨fun t peer => tasks t peer (Int.ne_of_lt (Int.lt_of_lt_of_le neg (Int.natCast_nonneg _))),
    fun p => groups p (Int.ne_of_lt (Int.lt_of_lt_of_le neg (Int.natCast_nonneg _)))⟩

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
