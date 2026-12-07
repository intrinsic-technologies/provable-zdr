import ProvableZdr.Gate.Proof.MachineProcsSignals
import ProvableZdr.Gate.Proof.MachineProcsGrowth
import ProvableZdr.Gate.Proof.Files.CreateRun
import ProvableZdr.Gate.Proof.Files.DefaultDelivery

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem Facts.noExec_of_empty {k : KernelData} {child tid task} (facts : Facts k child)
    (empty : k.pendingExecs.isEmpty = true) (found : k.task? tid = some task) : task.phase ≠ .exec := by
  intro phase
  have valid := facts.tasks
  unfold KernelData.tasksValid at valid
  simp only [Bool.and_eq_true] at valid
  have here := List.all_eq_true.mp valid.2 (tid, task)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  have pending := here.1.1.1.2
  have absent := Std.TreeMap.contains_of_isEmpty (a := tid) empty
  have self : (Task.Phase.exec != Task.Phase.exec) = false := by rfl
  rw [phase, self, absent] at pending
  exact absurd pending (by decide)

theorem Facts.fatalFromIdle {s u : KernelState} {pid status es out}
    {child} (old : Facts {s.external with current := none} child) (empty : s.external.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    Facts u.external child := by
  by_cases init : pid = .namespaceInit
  · subst pid
    exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init) ready.root ran).elim
  obtain ⟨task, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
  have permitted : pid.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit, init]
  rw [Files.fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  cases group : s.external.process? pid with
  | some g =>
    rw [fatal_with_peer _ _ group (Procs.fatal_has_peer found identity init) permitted] at ran
    cases ran
    apply Facts.groupExitFromIdle old
    · intro pair mem
      obtain ⟨listed, _⟩ := List.mem_filter.mp (List.mem_mergeSort.mp mem)
      have row : s.external.task? pair.1 = some pair.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
      exact ⟨row, old.noExec_of_empty empty row⟩
    · exact fun _ _ found _ => old.noExec_of_empty empty found
  | none =>
    have missing (c : Syscalls.Context) (same : c.kernel = s.external) :
        (Syscalls.Exit.fatal pid status).run c = .error (.invariant "an exiting thread group is missing") := by
      unfold Syscalls.Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, same, permitted,
        Syscalls.liftRequire, StateT.run_pure, Files.commit_group_eq, group]
      rfl
    simp only [Syscalls.runOutcome, missing {kernel := s.external, answers := []} rfl] at ran
    contradiction

theorem Facts.fatalDelivery {s u : KernelState} {pid status es out}
    {child} (old : Facts s.external child) (empty : s.external.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady s.external)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    Facts u.external child :=
  fatalFromIdle old.idle empty ready ran

private theorem finish_frame {s u : KernelState} {es out interrupted}
    {child} (old : Facts s.external child)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted = .next u out) :
    Facts u.external child := by
  rw [Files.finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact old
  | some v => obtain ⟨_,_⟩ := v; cases ran; exact old

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    {child} (old : Facts s.external child)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : Facts u.external child := by
  split at ran
  · exact finish_frame (s := {s with external := _}) (old.modifyTask_view t (fun task => {task with sharedSignalWake := false}) (fun _ _ => rfl) (fun _ _ => .inr rfl)) ran
  · exact finish_frame old ran

/-- An accepted pending-signal delivery pass returns, drops a signal,
or calls the fatal exit path. Dequeuing the signal preserves the root
namespace, the init task's group and the installed signal dispositions. -/
private theorem delivery_up_to_frame {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    {child} (old : Facts s.external child) (empty : s.external.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : Facts u.external child := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake old ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake old ran
    rename_i task isTask
    split at ran <;> try exact finish_wake old ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    have prior := old.dequeue isTask info
    have next := (Files.dequeue_signal_frame (info := info) ready isTask).2
    have noExec : k.pendingExecs.isEmpty = true := by
      unfold k Files.dequeueSignal
      dsimp only
      split <;> exact empty
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :=
      ih prior noExec next later
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [isDefault,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.fatalDelivery (s := {s with external := k}) noExec next ran


private theorem refresh {s u : KernelState} {tid es out child} (old : Facts s.external child)
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : Facts u.external child := by
  simp only [Rseq.onUserReturn] at step
  cases checked : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [checked] at step; cases stop <;> contradiction
  | ok k =>
    rw [checked] at step
    cases step
    unfold Rseq.refreshIfNotified at checked
    split at checked
    · apply Files.refresh_relation (fun a b => Facts a child → Facts b child) (fun _ => id)
        (fun f g => g ∘ f) _ _ _ checked old
      · intro a b addr bs ok facts
        exact (ReachedFacts.copy_to_user ⟨facts, facts.noNotification⟩ ok).toFacts
      · intro a tid facts
        apply facts.modifyTask_view
        · intro t found
          obtain ⟨reg, notify⟩ := row_rseq facts.tasks found
          simp [rowView, Rseq.clear, reg, notify]
        · exact fun _ _ => .inr rfl
      · intro a tid facts
        apply facts.modifyTask_view
        · intro t found
          simp [rowView, (row_rseq facts.tasks found).2]
        · exact fun _ _ => .inr rfl
    · cases checked
      exact old

private theorem with_refresh {u : KernelState} {tid out child} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → Facts v.external child) : Facts u.external child := by
  cases result with
  | next v es => exact refresh (preserve rfl) run
  | _ => cases run

/-- Walking the default and ignored signal dispositions, including the final rseq refresh,
preserves both process tables and the pending-fork guard. -/
theorem Facts.delivery {p : Machine.Platform} {s u : KernelState} {t es out intr growth child}
    (old : Facts s.external child) (empty : s.external.pendingExecs.isEmpty = true)
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) : Facts u.external child := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v es dispatched
  split at dispatched
  · split at dispatched
    · exact delivery_up_to_frame _ old empty ready dispatched
    · exact finish_frame old dispatched
  · exact finish_frame old dispatched

end ProvableZdr.Gate.Proof.Procs
