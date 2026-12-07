import ProvableZdr.Gate.Proof.Sub.KfChild.Calm
import ProvableZdr.Gate.Proof.Machine.ScheduleRows

/-! # (a) Default delivery leaves the delivering task calm

`Engine.deliverSignals` scans with fuel equal to the length of the task's private queue plus
its group's shared queue. Each pass takes one queued entry (`Files.dequeueSignal` erases it from
the queue it came from, `delivery_queue_origin`), so the fuel never runs out before the queues
do. Under `Files.DeliveryReady` a taken signal is dropped (ignored, or dropped by an unkillable
init) or kills the group: the commit sets the group's `groupExit` (`startGroupExit_commits`).
A scan that ends with no candidate has no unblocked private signal, and its finish clears the
shared wake. The rseq refresh after the scan keeps every signal view. The pass structure follows
`ScheduleRows.delivery` and `KernelFrame.signalScan`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem setter_modifyTask (k : KernelData) (t : Tid) (f : Task → Task)
    (keep : ∀ x, taskSignalView (f x) = taskSignalView x) : SetterFrame k (k.modifyTask t f) := by
  refine ⟨fun q => ?_, fun q => rfl⟩
  rw [task?_modifyTask]
  split
  · subst t
    cases k.task? q <;> simp [keep]
  · rfl

/-- The rseq refresh on return to user mode keeps every signal view. -/
theorem refresh_setter {v u : KernelState} {tid es out}
    (step : Rseq.onUserReturn tid (.next v es) = .next u out) : SetterFrame v.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases checked : Rseq.refreshIfNotified v.external tid with
  | error stop => rw [checked] at step; cases stop <;> contradiction
  | ok k =>
    rw [checked] at step
    cases step
    unfold Rseq.refreshIfNotified at checked
    split at checked
    · apply Files.refresh_relation SetterFrame SetterFrame.refl (fun a b => a.trans b) _ _ _ checked
      · exact fun ok => SetterFrame.userCopy ok
      · exact fun k t => setter_modifyTask k t _ (fun _ => rfl)
      · exact fun k t => setter_modifyTask k t _ (fun _ => rfl)
    · cases checked; exact .refl _

private theorem foldl_ne_none {α : Type} (f : Option α → α → Option α) (always : ∀ b x, f b x ≠ none)
    (l : List α) (ne : l ≠ []) : l.foldl f none ≠ none := by
  have keep : ∀ (l : List α) (b : Option α), b ≠ none → l.foldl f b ≠ none := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun b _ => ih _ (always b x)
  cases l with
  | nil => exact absurd rfl ne
  | cons y ys => exact keep ys _ (always none y)

/-- No candidate means no unblocked signal in the scanned queue. -/
theorem unblocked_of_next_none {task : Task} {queue : List Signal.Info}
    (none_ : task.nextSignal? queue = none) : task.unblockedSignals queue = [] := by
  unfold Task.nextSignal? at none_
  dsimp only at none_
  generalize hd : task.unblockedSignals queue = d at none_
  cases d with
  | nil => rfl
  | cons x xs =>
    exfalso
    split at none_
    · exact foldl_ne_none _ (by intro b y; cases b <;> simp <;> split <;> simp) _ (by simp) none_
    · rename_i faults
      exact foldl_ne_none _ (by intro b y; cases b <;> simp <;> split <;> simp) _
        (fun eq => faults (by rw [eq]; rfl)) none_

/-- After the wake-clearing finish, a task with no unblocked private signal is calm. -/
private theorem finish_calm {s u : KernelState} {t es out interrupted}
    (empty : ∀ task, s.external.task? t = some task → task.unblockedSignals = [])
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : CalmRow u.external t := by
  rw [KernelFrame.finish_external ran]
  dsimp only
  intro t' p' found _ _ _ _
  by_cases wake : (s.external.task? t).any (·.sharedSignalWake) = true
  · rw [ite_eq_left wake, task?_modifyTask, ite_eq_left rfl] at found
    cases row : s.external.task? t with
    | none => rw [row] at found; cases found
    | some task =>
      rw [row] at found
      cases found
      have same : ({task with sharedSignalWake := false} : Task).unblockedSignals = task.unblockedSignals := rfl
      simp [Task.signalPending, same, empty task row]
  · rw [ite_eq_right wake] at found
    rw [found] at wake
    have quiet : t'.sharedSignalWake = false := by simpa using wake
    simp [Task.signalPending, quiet, empty t' found]

/-- Taking one queued entry shortens the queues the scan reads. -/
private theorem dequeue_measure {k : KernelData} {t : Tid} {task : Task} {info : Signal.Info}
    (row : k.task? t = some task)
    (queued : info ∈ task.pendingSignals ∨ ∃ p, k.process? task.process = some p ∧ info ∈ p.sharedPending)
    (t' : Task) (found : (Files.dequeueSignal k t task info).task? t = some t') :
    t'.pendingSignals.length + ((Files.dequeueSignal k t task info).sharedPending t').length + 1 ≤
      task.pendingSignals.length + (k.sharedPending task).length := by
  unfold Files.dequeueSignal at found ⊢
  dsimp only at found ⊢
  by_cases private_ : task.pendingSignals.contains info = true
  · simp only [private_, ite_true, task?_modifyTask, task?_setTask, ite_true, Option.map_some,
      Option.some.injEq] at found
    subst t'
    have mem : info ∈ task.pendingSignals := by simpa using private_
    have len := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    simp only [private_, ite_true]
    change (task.pendingSignals.erase info).length + (k.sharedPending task).length + 1 ≤ _
    omega
  · simp only [private_, Bool.false_eq_true, ite_false, task?_modifyTask, ite_true] at found
    have lookup : (k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).task? t =
      some task := row
    rw [lookup] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst t'
    obtain ⟨p, group, mem⟩ : ∃ p, k.process? task.process = some p ∧ info ∈ p.sharedPending := by
      rcases queued with mem | shared
      · exact absurd (by simpa using mem) private_
      · exact shared
    simp only [private_, Bool.false_eq_true, ite_false]
    have after : (k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).process?
        task.process = some {p with sharedPending := p.sharedPending.erase info} := by
      change (k.processes.modify task.process _)[task.process]? = _
      rw [Std.TreeMap.getElem?_modify_self, show k.processes[task.process]? = some p from group]
      rfl
    have before : k.sharedPending task = p.sharedPending := by
      simp [KernelData.sharedPending, group]
    change task.pendingSignals.length + ((Option.map (fun x => x.sharedPending)
      ((k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).process?
        task.process)).getD []).length + 1 ≤ _
    rw [after, before]
    have len := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    simp only [Option.map_some, Option.getD_some]
    omega

/-- A fatal default signal commits the group of the delivering task. -/
private theorem fatal_calm {s u : KernelState} {pid status es out} {t : Tid} {task : Task}
    (ready : Files.DeliveryReady s.external) (row : s.external.task? t = some task) (owner : task.process = pid)
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    CalmRow u.external t := by
  subst owner
  by_cases init : task.process = .namespaceInit
  · rw [init] at ran
    exact ((privconst% ProvableZdr.Gate.Proof.Files.CreateRun ProvableZdr.Gate.Proof.Files.fatal_init) ready.root ran).elim
  generalize owner : task.process = pid at ran init
  obtain ⟨peer, found, identity⟩ := Option.map_eq_some_iff.mp ready.init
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
    intro t' p' found' group' _ live _
    have keep := (ScheduleRows.group_exit s.external pid g status (s.external.threadsInOrder pid)).tasks t
    dsimp only at found' group'
    rw [found', row] at keep
    have same : t'.process = task.process := congrArg (fun x => x.1) (Option.some.inj keep)
    have commit := startGroupExit_commits s.external group status (s.external.threadsInOrder pid)
    rw [same, owner] at group'
    rw [group'] at commit
    simp [live] at commit
  | none =>
    have missing (c : Syscalls.Context) (same : c.kernel = s.external) :
        (Syscalls.Exit.fatal pid status).run c = .error (.invariant "an exiting thread group is missing") := by
      unfold Syscalls.Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, same, permitted,
        Syscalls.liftRequire, StateT.run_pure, Files.commit_group_eq, group]
      rfl
    simp only [Syscalls.runOutcome, missing {kernel := s.external, answers := []} rfl] at ran
    contradiction

private theorem orElse_none {a b : Option Signal.Info} (h : (a <|> b) = none) : a = none := by
  cases a <;> simp_all

/-- The scan ends with the delivering task calm while its fuel covers both queues. -/
private theorem scan_calm {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (measure : ∀ task, s.external.task? t = some task →
      task.pendingSignals.length + (s.external.sharedPending task).length ≤ fuel)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : CalmRow u.external t := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    refine finish_calm (fun task row => ?_) ran
    have bound := measure task row
    have nil : task.pendingSignals = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Task.unblockedSignals, nil]
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran
    · rename_i missing
      refine finish_calm (fun task row => ?_) ran
      rw [missing] at row
      cases row
    · rename_i task isTask
      split at ran
      · rename_i empty
        refine finish_calm (fun task' row => ?_) ran
        rw [isTask] at row
        cases row
        exact unblocked_of_next_none (orElse_none empty)
      · rename_i info selected
        split at ran <;> try contradiction
        rename_i proc isProc
        let k := Files.dequeueSignal s.external t task info
        have next := (Files.dequeue_signal_frame (info := info) ready isTask).2
        have shrink := dequeue_measure isTask (delivery_queue_origin _ _ selected)
        have measure' : ∀ task', k.task? t = some task' →
            task'.pendingSignals.length + (k.sharedPending task').length ≤ fuel := by
          intro task' found
          have := shrink task' found
          have := measure task isTask
          change task'.pendingSignals.length +
            ((Files.dequeueSignal s.external t task info).sharedPending task').length ≤ fuel
          omega
        have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :
            CalmRow u.external t :=
          ih next measure' later
        split at ran
        · exact retry ran
        · rename_i notIgnored
          have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
            rcases ready.actions _ _ isProc _ with default | ignored
            · exact default
            · simp [Signal.Action.ignores,ignored] at notIgnored
          simp only [isDefault,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
          change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
            Step.Result.next u out at ran
          by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
          · rw [ite_eq_left protected_] at ran
            exact retry ran
          · rw [ite_eq_right protected_] at ran
            cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
            obtain ⟨t', p', ht, hp, ident, _⟩ := dequeue_queue_origin isTask isProc info
            exact fatal_calm (s := {s with external := k}) next ht ident ran

/-- (a) Default delivery leaves the delivering task calm. -/
theorem delivery_calm : DeliveryCalm := by
  intro p s u t es out intr growth ready ran
  unfold Engine.deliverSignals at ran
  have finish (res : Step.Result) (run : Rseq.onUserReturn t res = .next u out)
      (pre : ∀ v events, res = .next v events → CalmRow v.external t) : CalmRow u.external t := by
    cases res with
    | next v events => exact (pre v events rfl).setter (refresh_setter run)
    | _ => cases run
  apply finish _ ran
  intro v events body
  split at body
  · rename_i task row
    split at body
    · exact scan_calm _ ready (fun task' row' => by rw [row] at row'; cases row'; exact Nat.le_refl _) body
    · rename_i quiet
      rw [KernelFrame.finish_external body]
      intro t' p' found _ _ _ _
      rw [row] at found
      cases found
      simpa using quiet
  · rename_i missing
    rw [KernelFrame.finish_external body]
    intro t' _ found
    rw [missing] at found
    cases found

end ProvableZdr.Gate.Proof.Sub.KfChild
