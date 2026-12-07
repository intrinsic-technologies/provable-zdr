import ProvableZdr.Gate.Proof.Invariant.TimerSignalView

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem begin_thread_view (k : KernelData) (tid task status entered) :
    signalView (Exit.beginThread k tid task status entered) = signalView k := by
  unfold Exit.beginThread
  dsimp only [Id.run,bind,pure]
  split
  · rfl
  · let v := k.retargetSignals tid task (~~~task.blockedSignals)
    let store := match task.phase with | .starting _ addr => some addr | _ => none
    let work : Task.ExitWork := ⟨status, .cleanup, store, task.heldWait, entered⟩
    let update (t : Task) := Rseq.clear { t with phase := .exiting work, pendingSignals := [] }
    have kept := (signalView_modify v tid update (fun _ => rfl)).trans (signalView_retarget k tid task _)
    let post := v.modifyTask tid update
    change signalView (if !post.onlyLiveThread tid task.process then post else
      post.modifyProcess task.process fun group => {group with groupExit := group.groupExit <|> some status}) = _
    split <;> exact kept

private theorem commit_view {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members,last)) : signalView last.kernel = signalView ctx.kernel := by
  have fold (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
      signalView (threads.foldl (fun k (id,t) => Exit.beginThread k id t status false) k) = signalView k := by
    induction threads generalizing k with
    | nil => rfl
    | cons p tail ih => exact (ih _).trans (begin_thread_view _ _ _ _ _)
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases lookup : ctx.kernel.process? pid with
  | none => rw [lookup] at ran; contradiction
  | some g => rw [lookup] at ran; cases ran; apply fold

/-- With global init present, fatal delivery can queue an entire group for exit.
The immediate last-group teardown cannot be taken by a different process. -/
private theorem fatal_view {ctx last : Context} {pid status value}
    (process : ctx.kernel.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (ran : (Exit.fatal pid status).run ctx = .ok (value,last)) :
    signalView last.kernel = signalView ctx.kernel := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  by_cases same : pid = .namespaceInit
  · subst pid
    simp only [process] at ran
    contradiction
  · obtain ⟨task,found,group⟩ := init
    have less := (privconst% ProvableZdr.Gate.Proof.Files.FatalFrame ProvableZdr.Gate.Proof.Files.fewer_threads) found
      (fun eq => same (eq.symm.trans group))
    cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
    | error err => rw [allowed] at ran; contradiction
    | ok x =>
      cases x
      simp only [allowed,liftRequire,StateT.run_pure,pure_bind] at ran
      cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
      | error err => rw [commit] at ran; contradiction
      | ok pair =>
        obtain ⟨members,mid⟩ := pair
        have noFast : (members.length == mid.kernel.tasks.size) = false := by
          rw [(Files.commit_group_frame commit).1,
            (privconst% ProvableZdr.Gate.Proof.Files.FatalFrame ProvableZdr.Gate.Proof.Files.commit_count) commit]
          exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
        rw [commit] at ran
        dsimp only [bind,Except.bind] at ran
        simp only [noFast,Bool.false_and,Bool.false_eq_true,ite_false] at ran
        cases ran
        exact commit_view (last := mid) commit

theorem fatal_delivery_view {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced = .next u emitted) :
    signalView u.external = signalView s.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have facts : k.hostFacts = s.external.hostFacts ∧ k.tasks = s.external.tasks ∧
      signalView k = signalView s.external := by
    unfold k KernelData.clearUnkillable
    repeat' first | exact ⟨rfl,rfl,rfl⟩ | split
  rw [Files.fatal_delivery_eq] at step
  change (match runOutcome k [] (Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : runOutcome k [] (Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step
    cases step
    unfold runOutcome at result
    dsimp only [bind,Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value,last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact (fatal_view (by simpa only [facts.1] using root)
      (by simpa only [KernelData.task?,facts.2.1] using init) executed).trans facts.2.2

end ProvableZdr.Gate.Proof.Timerfd
