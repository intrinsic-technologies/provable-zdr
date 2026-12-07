import ProvableZdr.Gate.Proof.Machine.Quiet.RunSafe

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem finish {s : KernelState} {tid : Tid} {task : Task}
    (row : s.external.task? tid = some task) (off : task.rseqNotify = false) (es intr) :
    Quiet.SafeResult (Rseq.onUserReturn tid
      ((privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr)) := by
  have refresh : Rseq.refreshIfNotified s.external tid = .ok s.external := by
    simp [Rseq.refreshIfNotified, row, off]
  rw [Files.finish_signal_eq]
  cases intr with
  | none => simp [Rseq.onUserReturn, refresh, Quiet.SafeResult]
  | some pair =>
    obtain ⟨nr, code⟩ := pair
    change Quiet.SafeResult (Rseq.onUserReturn tid (.next (Engine.settleInterrupted s nr code none) es))
    simp only [Rseq.onUserReturn, show (Engine.settleInterrupted s nr code none).external = s.external from rfl,
      refresh, Quiet.SafeResult]

private theorem scanZero {s : KernelState} {tid : Tid} {task : Task}
    (row : s.external.task? tid = some task) (off : task.rseqNotify = false) (es intr) :
    Quiet.SafeResult (Rseq.onUserReturn tid (Engine.deliverSignalsUpTo P 0 s tid es intr)) := by
  rw [Engine.deliverSignalsUpTo]
  split
  · apply finish (task := {task with sharedSignalWake := false}) _ off
    simp [task?_modifyTask, row]
  · exact finish row off _ _

private theorem scan (fuel : Nat) {s : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (row : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (off : task.rseqNotify = false) (other : task.process ≠ .namespaceInit)
    (peer : (s.external.task? pid1).map Task.process = some ProcessId.namespaceInit)
    (actions : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    (signals : ∀ i : Signal.Info, i ∈ task.pendingSignals ∨ i ∈ proc.sharedPending →
      Signal.defaultAction i.number ≠ .stop) (es intr) :
    Quiet.SafeResult (Rseq.onUserReturn tid (Engine.deliverSignalsUpTo P fuel s tid es intr)) := by
  induction fuel generalizing s task proc with
  | zero => exact scanZero row off _ _
  | succ fuel ih =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none =>
      rw [delivery_no_candidate row chosen fuel es intr {}]
      exact scanZero row off _ _
    | some info =>
      let k := dequeueSignal s.external tid task info
      obtain ⟨t,p,ht,hp,ident,acts,privateQ,sharedQ⟩ := dequeue_queue_origin row group info
      have newGroup : k.process? t.process = some p := ident ▸ hp
      have child : tid ≠ pid1 := by
        rintro rfl
        rw [row] at peer
        exact other (Option.some.inj peer)
      have newPeer : (k.task? pid1).map Task.process = some ProcessId.namespaceInit := by
        unfold k dequeueSignal
        split
        · simpa only [task?_modifyTask, task?_setTask, ite_eq_right child] using peer
        · simp only [task?_modifyTask, ite_eq_right child]
          exact peer
      cases ignored : (proc.action info.number).ignores info.number with
      | true =>
        rw [(delivery_ignored_branch row group chosen ignored fuel es intr {}).1]
        have notify : t.rseqNotify = task.rseqNotify := by
          unfold dequeueSignal at ht
          split at ht
          · simp only [task?_modifyTask, task?_setTask, ite_true, Option.map_some,
              Option.some.injEq] at ht
            subst t
            rfl
          · have lookup (f : Process → Process) :
                (s.external.modifyProcess task.process f).task? tid = some task := row
            simp only [task?_modifyTask, ite_true, lookup, Option.map_some,
              Option.some.injEq] at ht
            subst t
            rfl
        exact ih ht newGroup (notify.trans off) (ident ▸ other) newPeer
          (fun n => by simpa [Process.action, acts] using actions n)
          (fun i mem => signals i (mem.imp (privateQ i) (sharedQ i)))
      | false =>
        have defaulted := actions info.number ignored
        have queued : info ∈ task.pendingSignals ∨ info ∈ proc.sharedPending := by
          rcases delivery_queue_origin _ _ chosen with privateQ | ⟨p, gp, mem⟩
          · exact Or.inl privateQ
          · cases Option.some.inj (group.symm.trans gp)
            exact Or.inr mem
        cases action : Signal.defaultAction info.number with
        | stop => exact (signals info queued action).elim
        | ignore => simp [Signal.Action.ignores, defaulted, action] at ignored
        | terminate core =>
          rw [delivery_fatal_branch row group chosen other ignored defaulted action]
          obtain ⟨parent,found,init⟩ := Option.map_eq_some_iff.mp newPeer
          rw [Files.fatal_delivery_eq]
          change Quiet.SafeResult (Rseq.onUserReturn tid (match Syscalls.runOutcome k []
              (Syscalls.Exit.fatal task.process (.killed info.number core)) with
            | .ok result => .next {s with external := result.kernel} (es ++ result.events)
            | .error stop => .ofStop .unsupportedForm stop))
          rw [fatal_with_peer k _ hp (Procs.fatal_has_peer found init other)
            (by simp [ProcessId.requireNotGlobalInit, other])]
          exact True.intro

/-- At the installed child context, default and ignored dispositions finish the
scan or begin child exit. The surviving PID 1 row witnesses an outside peer. -/
theorem childDelivery {s : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (row : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (off : task.rseqNotify = false) (other : task.process ≠ .namespaceInit)
    (peer : (s.external.task? pid1).map Task.process = some ProcessId.namespaceInit)
    (actions : ∀ n, (proc.action n).handler = Signal.SIG_DFL ∨ (proc.action n).handler = Signal.SIG_IGN)
    (signals : ∀ i : Signal.Info, i ∈ task.pendingSignals ∨ i ∈ proc.sharedPending →
      Signal.defaultAction i.number ≠ .stop) (es intr) :
    Quiet.SafeResult (Engine.deliverSignals P s tid es intr) := by
  unfold Engine.deliverSignals
  simp only [row]
  split
  · apply scan _ row group off other peer _ signals
    intro n take
    rcases actions n with dfl | ign
    · exact dfl
    · simp [Signal.Action.ignores, ign] at take
  · exact finish row off _ _

end ProvableZdr.Gate.Proof.Extra.KernelStop
