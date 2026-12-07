import ProvableZdr.Gate.Proof.Files.Return
import ProvableZdr.Gate.Proof.Files.Caller

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

def replyTaskFields (t : Task) :=
  (t.process,t.exitWork,t.seccompFilters,t.pendingSignals,t.sharedSignalWake,t.blockedSignals)

/-- The task and namespace projections used by the reply transport proof. -/
def replyProcessView (k : KernelData) (tid : Tid) :=
  (k.hostFacts.nestedPidNamespace,k.namespaceReaper,k.process? .namespaceInit,(k.task? tid).map replyTaskFields)

private def returnView (k : KernelData) (tid : Tid) :=
  ((k.task? tid).map Task.phase,k.drivers.nsmRequests,replyProcessView k tid)

private theorem cow_page_view (k : KernelData) (sid page tid) :
    returnView ((k.copyFilePage sid page).getD k) tid = returnView k tid := by
  cases copied : k.copyFilePage sid page with
  | none => rfl
  | some u =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
    rfl

private theorem copy_view {k u : KernelData} {addr bs} (copied : k.copyToUser addr bs = some u) (tid : Tid) :
    returnView u tid = returnView k tid := by
  unfold KernelData.copyToUser at copied
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
  obtain ⟨t,_,sp,_,back,_,rfl⟩ := copied
  have go (k : KernelData) (page count : Nat) :
      returnView (KernelData.copyFilePages.go t.space k page count) tid = returnView k tid := by
    induction count generalizing k page with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact ih _ _ | exact (ih _ _).trans (cow_page_view ..) | split
  change returnView (k.copyFilePages t.space addr bs.length) tid = _
  unfold KernelData.copyFilePages
  split <;> first | rfl | exact go _ _ _

private theorem refresh_view {k u : KernelData} {tid} (ran : Rseq.refreshIfNotified k tid = .ok u) :
    returnView u tid = returnView k tid := by
  unfold Rseq.refreshIfNotified at ran
  split at ran
  · apply Files.refresh_relation (fun a b => returnView b tid = returnView a tid) (fun _ => rfl)
      (fun a b => b.trans a) (fun copy => copy_view copy tid) _ _ ran
    all_goals
      intro before t
      unfold returnView replyProcessView
      simp only [task?_modifyTask]
      split <;> first | rfl | (subst t; cases before.task? tid <;> rfl)
  · cases ran; rfl

/-- An accepted, signal-quiet return carries the handler value into the
physical RAX. Even a registered rseq area preserves user phase and the NSM log. -/
theorem completed_reply_view {s u : KernelState} {r : Result} {tid es v}
    (out : r.outcome = .returns v) (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? tid).map Task.phase = some .user ∧
      (Machine.ThreadContext.capture u).get .rax = v ∧ es = r.events ∧ u.external.drivers.nsmRequests = r.kernel.drivers.nsmRequests ∧
      replyProcessView u.external tid = replyProcessView r.kernel tid := by
  simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
  split at done_ <;> try contradiction
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp [caller] at done_
  | some c =>
    simp only [caller] at done_
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry v)
    have present : resumed.external.task? tid = some {c.task with phase := .user} := by
      simp [resumed,Engine.resumeSyscall,task?_setTask]
    change Engine.deliverSignals P resumed tid r.events = .next u es at done_
    have q : ({c.task with phase := .user} : Task).signalPending = false := quiet c.task (Option.get_mem c.present)
    simp only [Engine.deliverSignals,present,q,Bool.false_eq_true,ite_false] at done_
    change Rseq.onUserReturn tid (.next resumed r.events) = .next u es at done_
    simp only [Rseq.onUserReturn] at done_
    cases refreshed : Rseq.refreshIfNotified resumed.external tid with
    | error stop => rw [refreshed] at done_; cases stop <;> contradiction
    | ok k =>
      rw [refreshed] at done_
      cases done_
      have same := refresh_view refreshed
      have ph := congrArg Prod.fst same
      have pair := congrArg Prod.snd same
      have ns := congrArg Prod.fst pair
      have fields := congrArg Prod.snd pair
      have resumedFields : replyProcessView resumed.external tid = replyProcessView r.kernel tid := by
        change replyProcessView (r.kernel.setTask tid {c.task with phase := .user}) tid = _
        have original : r.kernel.task? tid = some c.task := Option.get_mem c.present
        change (_,_,_,((r.kernel.setTask tid {c.task with phase := .user}).task? tid).map replyTaskFields) =
          (r.kernel.hostFacts.nestedPidNamespace,r.kernel.namespaceReaper,r.kernel.process? .namespaceInit,
            (r.kernel.task? tid).map replyTaskFields)
        simp only [task?_setTask,ite_true,original,Option.map_some]
        have alive : c.task.exitWork = none := by
          have is := c.pending
          change c.task.phase.syscallEntry?.isSome = true at is
          cases ph : c.task.phase <;> simp_all [Task.exitWork,Task.Phase.syscallEntry?]
        change (_,_,_,some (c.task.process,(none : Option Task.ExitWork),c.task.seccompFilters,
          c.task.pendingSignals,c.task.sharedSignalWake,c.task.blockedSignals)) = _
        simp [replyTaskFields,alive,KernelData.setTask,KernelData.process?]
      change (k.task? tid).map Task.phase = (resumed.external.task? tid).map Task.phase at ph
      rw [present] at ph
      refine ⟨ph,?_,rfl,ns,fields.trans resumedFields⟩
      change (c.entry.context.set .rax v).get .rax = v
      simp [Machine.ThreadContext.get,Machine.ThreadContext.set]

/-- Register, event and NSM projections of the completed reply. -/
theorem completed_reply_value {s u : KernelState} {r : Result} {tid es v}
    (out : r.outcome = .returns v) (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? tid).map Task.phase = some .user ∧
      (Machine.ThreadContext.capture u).get .rax = v ∧ es = r.events ∧ u.external.drivers.nsmRequests = r.kernel.drivers.nsmRequests := by
  obtain ⟨ph,rax,events,log,_⟩ := completed_reply_view out quiet done_
  exact ⟨ph,rax,events,log⟩

/-- Read the return register through the frozen trace's accepted call observation. -/
theorem observed_completed_result {s u : KernelState} {answers es c v}
    (seen : (Edge.mk s (.reply answers) u es).call = some c)
    (user : (u.external.task? c.tid).map Task.phase = some .user)
    (rax : (Machine.ThreadContext.capture u).get .rax = v) : c.result = some v.toInt := by
  cases current : s.external.current with
  | none => simp [Edge.call,current] at seen
  | some tid =>
    cases pending : s.external.pendingSyscall? tid with
    | none => simp [Edge.call,current,pending] at seen
    | some call =>
      simp only [Edge.call,current,pending,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at seen
      subst c
      cases found : u.external.task? tid with
      | none => simp [found] at user
      | some t =>
        simp [found] at user
        simp [user,rax]

/-- The trace observes the value and event list of a quiet returning syscall,
including a return that refreshes a registered rseq area. -/
theorem completed_reply_observation {s u : KernelState} {r : Result} {answers es c v}
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (out : r.outcome = .returns v) (quiet : ∀ t, r.kernel.task? c.tid = some t → t.signalPending = false)
    (done_ : Engine.completeSyscall P s c.tid r = .next u es) :
    c.result = some v.toInt ∧ es = r.events := by
  obtain ⟨user,rax,events,_⟩ := completed_reply_value out quiet done_
  exact ⟨observed_completed_result call user rax,events⟩

end ProvableZdr.Gate.Proof.Cleanup
