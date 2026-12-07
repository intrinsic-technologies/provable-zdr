import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

/-! # Child kill transitions: shared helpers

Helpers for the `Frame.sigkillProvenance` cases over schedule, resume and reply edges.

* `transition_of_setter_prefix`: a prefix of the edge that keeps every signal view of the tasks
  and processes (`SetterFrame`) does not change the child's transition.
* `continuous_present`: a continuous fork child of a reached history is present at its end.
* `transition_of_retained_views`: an edge that keeps the child's process row and signal view,
  emits no exit and makes no kill call is a transition of the child. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "Delivered" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive
local notation "DyingK" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill
local notation "Exits" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits
local notation "FatalStep" => privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep

/-- Signal-view-preserving tables keep the child's liveness, kill commitment and group exit. -/
theorem views_of_setter {s mid : KernelState} (frame : SetterFrame s.external mid.external) (tid : Tid) :
    Alive tid mid = Alive tid s ∧ DyingK tid mid = DyingK tid s ∧
      (mid.external.process? tid.toProcessId).bind Process.groupExit =
        (s.external.process? tid.toProcessId).bind Process.groupExit := by
  have tasks := frame.tasks tid
  have work : (mid.external.task? tid).map Task.exitWork = (s.external.task? tid).map Task.exitWork := by
    have same := congrArg (fun row => row.map (fun fields => fields.2.1)) tasks
    simpa only [Option.map_map, Function.comp_def, taskSignalView] using same
  have procs := frame.processes tid.toProcessId
  cases hm : mid.external.process? tid.toProcessId with
  | none =>
    have hs : s.external.process? tid.toProcessId = none := by
      cases hs : s.external.process? tid.toProcessId with
      | none => rfl
      | some _ => simp [hm, hs] at procs
    refine ⟨?_, ?_, by rw [hs]⟩
    · change ((mid.external.task? tid).any _ && (mid.external.process? tid.toProcessId).any _) =
        ((s.external.task? tid).any _ && (s.external.process? tid.toProcessId).any _)
      simp [hm, hs]
    · let killed := fun st => match st with | ExitStatus.killed sig _ => sig == Signal.SIGKILL | _ => false
      change ((mid.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
          (mid.external.task? tid).any (fun t => t.exitWork.any (fun w => killed w.status))) =
        ((s.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
          (s.external.task? tid).any (fun t => t.exitWork.any (fun w => killed w.status)))
      have eq := congrArg (fun v => v.any (fun row => row.any (fun w => killed w.status))) work
      cases ht : mid.external.task? tid <;> cases hu : s.external.task? tid <;>
        simp_all
  | some p =>
    obtain ⟨old, was, _, group, leader⟩ := frame.retained hm
    have ad := (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.alive_dying_of_exit_fields)
      hm was group leader tasks
    exact ⟨ad.1, ad.2, by simp [was, group]⟩

/-- A signal-view-preserving prefix of an edge keeps the child's transition. -/
theorem transition_of_setter_prefix {s mid u : KernelState} {d es} {tid : Tid}
    (frame : SetterFrame s.external mid.external)
    (kill : KillCall tid ⟨s,d,u,es⟩ = KillCall tid ⟨mid,d,u,es⟩)
    (handled : ChildKillTransition tid ⟨mid,d,u,es⟩) : ChildKillTransition tid ⟨s,d,u,es⟩ := by
  obtain ⟨alive, dying, group⟩ := views_of_setter frame tid
  have delivered : Delivered tid ⟨s,d,u,es⟩ = Delivered tid ⟨mid,d,u,es⟩ := by
    change (Alive tid s && _) = (Alive tid mid && _)
    rw [alive]
    rfl
  constructor
  · intro live
    obtain ⟨before, noKill⟩ := handled.alive live
    exact ⟨alive ▸ before, kill.trans noKill⟩
  · intro marked fresh
    obtain ⟨before, sent, seen⟩ := handled.first marked (by
      change DyingK tid mid = false
      rw [dying]; exact fresh)
    exact ⟨alive ▸ before, kill.trans sent, delivered.trans seen⟩
  · intro seen
    exact handled.delivery (delivered.symm.trans seen)
  · intro core old
    apply handled.persists core
    change (mid.external.process? tid.toProcessId).bind Process.groupExit = _
    rw [group]; exact old

/-- The child of a continuous fork in a reached history is present at the history's end. -/
theorem continuous_present {m : Model} {h : List Edge} {s : KernelState} (reach : Reached m h s)
    {q : Tid} (fork : ContinuousFork h q) : (s.external.process? q.toProcessId).isSome = true := by
  obtain ⟨i, e, c, atI, _, _, _, _, continuous⟩ := fork
  cases reach with
  | boot => simp at atI
  | @snoc pre s' d _ es _ _ =>
    have lt : i < pre.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp atI).1
      simpa using this
    have last : (pre ++ [⟨s',d,s,es⟩])[pre.length]? = some ⟨s',d,s,es⟩ := by simp
    exact continuous pre.length _ (by omega) last

/-- An edge that keeps the child's process row and signal view, emits no exit and makes no kill
call is a transition of the child. -/
theorem transition_of_retained_views {s u : KernelState} {d es} {tid : Tid} {p : Process}
    (present : u.external.process? tid.toProcessId = some p)
    (old : s.external.process? tid.toProcessId = some p)
    (view : (u.external.task? tid).map taskSignalView = (s.external.task? tid).map taskSignalView)
    (noCall : KillCall tid ⟨s,d,u,es⟩ = false) (noExit : ∀ pid st, Event.exit pid st ∉ es) :
    ChildKillTransition tid ⟨s,d,u,es⟩ :=
  (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.transition_of_retained_observations)
    present old
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.alive_dying_of_retained_views)
      present old view).1
    ((privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.alive_dying_of_retained_views)
      present old view).2 noCall noExit


/-! ## Signal delivery on a schedule edge -/

/-- Delivery to a child with default dispositions emits exactly the given events. -/
theorem delivery_scan_events (fuel : Nat) {s u : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    {events interrupted growths es}
    (edge : Engine.deliverSignalsUpTo P fuel s tid events interrupted growths = .next u es) :
    es = events := by
  induction fuel generalizing s task proc with
  | zero => exact (delivery_zero_frame edge).2.1
  | succ fuel ih =>
    cases chosen : task.nextSignal? <|> task.nextSignal? (s.external.sharedForDelivery task) with
    | none => rw [delivery_no_candidate found chosen] at edge; exact (delivery_zero_frame edge).2.1
    | some info =>
      have nonInit : task.process ≠ .namespaceInit := by simpa [leader] using child
      let mid : KernelState := {s with external := dequeueSignal s.external tid task info}
      obtain ⟨t, p, ht, hp, ident, actions, _, _⟩ := dequeue_queue_origin found group info
      have sameAction (n : Nat) : p.action n = proc.action n := by simp [Process.action, actions]
      have root := dequeue_child_parent parent other nonInit info
      cases ignored : (proc.action info.number).ignores info.number with
      | true =>
        rw [(delivery_ignored_branch found group chosen ignored fuel events interrupted growths).1] at edge
        exact ih (s := mid) ht (by rw [ident]; exact hp) (ident.trans leader) root
          (fun n => by simpa only [sameAction] using defaults n) edge
      | false =>
        have defaulted := defaults info.number ignored
        cases action : Signal.defaultAction info.number with
        | terminate core =>
          rw [delivery_fatal_branch found group chosen nonInit ignored defaulted action] at edge
          exact (child_fatal_step (s := mid) root nonInit hp _ _ _ edge).2
        | ignore | stop =>
          rw [Engine.deliverSignalsUpTo] at edge
          simp [found, chosen, group, ignored, defaulted, KernelData.unkillable, nonInit, action] at edge

theorem deliverSignals_events {s u : KernelState} {tid : Tid} {task : Task} {proc : Process}
    (found : s.external.task? tid = some task) (group : s.external.process? task.process = some proc)
    (leader : task.process = tid.toProcessId) (other : tid ≠ pid1)
    (child : tid.toProcessId ≠ .namespaceInit) (parent : Pid1ProcessFacts s.external)
    (defaults : ∀ n, (proc.action n).ignores n = false → (proc.action n).handler = Signal.SIG_DFL)
    {events interrupted growths es}
    (edge : Engine.deliverSignals P s tid events interrupted growths = .next u es) : es = events := by
  unfold Engine.deliverSignals at edge
  rw [found] at edge
  obtain ⟨mid, scan, _⟩ := onUserReturn_processView edge
  cases pending : task.signalPending with
  | true =>
    simp only [pending, ite_true] at scan
    exact delivery_scan_events _ found group leader other child parent defaults scan
  | false =>
    simp only [pending, Bool.false_eq_true, ite_false] at scan
    cases interrupted with
    | none => cases scan; rfl
    | some pair => obtain ⟨number, code⟩ := pair; cases scan; rfl

/-- The return-to-user refresh of one task keeps the tables of every other task. -/
theorem onUserReturn_other {mid u : KernelState} {t q : Tid} {es out} (other : t ≠ q)
    (done : Rseq.onUserReturn t (.next mid es) = .next u out) :
    out = es ∧ u.external.processes = mid.external.processes ∧ u.external.task? q = mid.external.task? q := by
  simp only [Rseq.onUserReturn] at done
  cases refreshed : Rseq.refreshIfNotified mid.external t with
  | error stop => rw [refreshed] at done; cases stop <;> contradiction
  | ok next =>
    rw [refreshed] at done
    cases done
    unfold Rseq.refreshIfNotified at refreshed
    split at refreshed
    · obtain ⟨view, row⟩ := rseq_refresh_other other refreshed
      exact ⟨rfl, congrArg Prod.fst view, row⟩
    · cases refreshed; exact ⟨rfl, rfl, rfl⟩

/-- Delivery to a task without a pending signal, for any interrupted syscall, keeps the
process table and every other task. -/
theorem quiet_deliver_other {s u : KernelState} {t q : Tid} {task : Task} {events interrupted growths es}
    (other : t ≠ q) (found : s.external.task? t = some task) (off : task.signalPending = false)
    (done : Engine.deliverSignals P s t events interrupted growths = .next u es) :
    es = events ∧ u.external.processes = s.external.processes ∧ u.external.task? q = s.external.task? q := by
  unfold Engine.deliverSignals at done
  rw [found] at done
  simp only [off, Bool.false_eq_true, ite_false] at done
  obtain ⟨mid, scan, _⟩ := onUserReturn_processView done
  rw [scan] at done
  obtain ⟨_, groups, row⟩ := onUserReturn_other other done
  have same : mid.external = s.external ∧ es = events := by
    cases interrupted with
    | none => cases scan; exact ⟨rfl, rfl⟩
    | some pair => obtain ⟨number, code⟩ := pair; cases scan; exact ⟨rfl, rfl⟩
  rw [same.1] at groups row
  exact ⟨same.2, groups, row⟩

/-! ## The shape of an accepted schedule -/

theorem pid1_setTask {k : KernelData} (facts : Pid1ProcessFacts k) (tid : Tid) (task : Task)
    (keep : ∀ t, k.task? pid1 = some t → tid = pid1 →
      task.process = t.process ∧ task.exitWork = none ∧ task.seccompFilters = t.seccompFilters) :
    Pid1ProcessFacts (k.setTask tid task) := by
  refine ⟨facts.rootNamespace, facts.reaper, ?_, facts.group⟩
  obtain ⟨t, ht, id, live, filters⟩ := facts.task
  by_cases eq : tid = pid1
  · obtain ⟨p, e, f⟩ := keep t ht eq
    exact ⟨task, by rw [LinuxUserProofs.task?_setTask, ite_eq_left eq], p.trans id, e, f.trans filters⟩
  · exact ⟨t, by rw [LinuxUserProofs.task?_setTask, ite_eq_right eq]; exact ht, id, live, filters⟩

theorem setter_setTask {k u : KernelData} (base : SetterFrame k u) {tid : Tid} {old next : Task}
    (found : k.task? tid = some old) (same : taskSignalView next = taskSignalView old) :
    SetterFrame k (u.setTask tid next) := by
  refine ⟨?_, base.processes⟩
  intro q
  rw [LinuxUserProofs.task?_setTask]
  by_cases eq : tid = q
  · subst q; simp [found, same]
  · simpa [eq] using base.tasks q

/-- After the outgoing context is saved and the target is selected, a schedule either keeps
every signal view, stages the target's committed group exit, or delivers signals to it. -/
inductive ScheduleEnd (s : KernelState) (t : Tid) : KernelState → List Event → Prop where
  | switched {u : KernelState} : SetterFrame s.external u.external → ScheduleEnd s t u []
  | killed {mid next u : KernelState} {pid : ProcessId} {proc : Process} {status : ExitStatus} {es} :
      SetterFrame s.external mid.external → Pid1ProcessFacts mid.external →
      mid.external.process? pid = some proc → proc.groupExit = some status →
      FatalStep mid pid status [] false = .next next es →
      u.external.tasks = next.external.tasks → u.external.processes = next.external.processes →
      ScheduleEnd s t u es
  | delivered {mid u : KernelState} {task : Task} {intr es} :
      SetterFrame s.external mid.external → Pid1ProcessFacts mid.external →
      mid.external.processes = s.external.processes → mid.external.task? t = some task →
      task.exitWork = none → (s.external.process? task.process).bind Process.groupExit = none →
      Engine.deliverSignals P mid t [] intr = .next u es → ScheduleEnd s t u es

def SchedulePost (s : KernelState) (t : Tid) : Step.Result → Prop
  | .next u es => ScheduleEnd s t u es
  | _ => True

structure SchedulePre (s : KernelState) (t : Tid) (task : Task) (k : KernelData) : Prop where
  frame : SetterFrame s.external k
  groups : k.processes = s.external.processes
  parent : Pid1ProcessFacts k
  found : k.task? t = some task

set_option maxHeartbeats 1200000 in
theorem schedule_end {s : KernelState} (t : Tid) (parent : Pid1ProcessFacts s.external) :
    SchedulePost s t (Engine.schedule P s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact ScheduleEnd.switched (.refl _) | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match FatalStep {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals P {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (pre : SchedulePre s t ref.task k) (i j) :
          SchedulePost s t (finish k i j) := by
        have selFrame : SetterFrame s.external {k with current := some t} :=
          pre.frame.trans (.of_tables rfl rfl)
        have selParent : Pid1ProcessFacts {k with current := some t} := pre.parent.of_tables rfl rfl rfl rfl
        unfold finish
        simp only [Id.run]
        split
        · exact .switched selFrame
        · next noWork =>
          have work : ref.task.exitWork = none := by simpa using noWork
          split
          · next status committed =>
            obtain ⟨proc, hp, hg⟩ := Option.bind_eq_some_iff.mp committed
            have atK : ({k with current := some t} : KernelData).process? ref.task.process = some proc := by
              change k.processes.get? _ = _
              rw [pre.groups]; exact hp
            cases ran : FatalStep {s with external := {k with current := some t}} ref.task.process status [] false with
            | next next events =>
              dsimp only
              split
              · exact .killed selFrame selParent atK hg ran rfl rfl
              · exact .killed selFrame selParent atK hg ran rfl rfl
            | _ => trivial
          · next none_case =>
            have uncommitted : (s.external.process? ref.task.process).bind Process.groupExit = none := by
              cases h : (s.external.process? ref.task.process).bind Process.groupExit with
              | none => rfl
              | some st => exact (none_case st h).elim
            have deliver (mid : KernelState) (intr) (frame : SetterFrame s.external mid.external)
                (pp : Pid1ProcessFacts mid.external) (groups : mid.external.processes = s.external.processes)
                (found : mid.external.task? t = some {ref.task with phase := .user}) :
                SchedulePost s t (Engine.deliverSignals P mid t [] intr) := by
              cases run : Engine.deliverSignals P mid t [] intr with
              | next u out => exact .delivered frame pp groups found rfl uncommitted run
              | _ => trivial
            cases i with
            | none => exact .switched selFrame
            | some c =>
              apply deliver {c.installUser s with
                  external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}} j
                (setter_setTask selFrame target ?_) (pid1_setTask selParent t _ ?_) pre.groups
                (by simp [LinuxUserProofs.task?_setTask])
              · simp only [taskSignalView, work]; rfl
              · intro t0 h0 eq
                have h1 : k.task? t = some t0 := by rw [eq]; exact h0
                have same : t0 = ref.task := Option.some.inj (h1.symm.trans pre.found)
                subst same
                exact ⟨rfl, rfl, rfl⟩
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : SchedulePost s t (outgoing i j) := by
        have parked {tid task} (cur : s.external.current = some tid) (found : s.external.task? tid = some task)
            (phase : task.phase = .user) :
            SchedulePre s t ref.task (s.external.setTask tid
              {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) := by
          have other : tid ≠ t := by
            intro eq; subst eq; exact current (by simp [cur])
          refine ⟨setter_setTask (.refl _) found ?_, rfl, pid1_setTask parent tid _ ?_, ?_⟩
          · simp [taskSignalView, Task.exitWork, phase, Rseq.scheduleRefresh]
          · intro t0 h0 eq
            rw [eq] at found
            have same : t0 = task := Option.some.inj (h0.symm.trans found)
            subst same
            exact ⟨rfl, rfl, rfl⟩
          · rw [LinuxUserProofs.task?_setTask, ite_eq_right other]; exact target
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ ⟨.refl _, rfl, parent, target⟩ _ _
          | exact tail _ (parked (by assumption) (by assumption) (by assumption)) _ _
          | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

theorem schedule_step_end {s u : KernelState} {t : Tid} {es} (parent : Pid1ProcessFacts s.external)
    (step : Engine.step P s (.schedule t) = .next u es) : ScheduleEnd s t u es := by
  have sched : Engine.schedule P s t = .next u es := by
    simp only [Engine.step] at step
    split at step <;> first | contradiction | exact step
  have post := schedule_end t parent
  rw [sched] at post
  exact post


/-! ## The child transition on a schedule edge -/

/-- Staging an already committed group exit of the child is a transition of the child. -/
theorem killed_transition {s mid next u : KernelState} {t tid : Tid} {proc : Process} {status : ExitStatus} {es}
    (frame : SetterFrame s.external mid.external) (parent : Pid1ProcessFacts mid.external)
    (found : mid.external.process? tid.toProcessId = some proc) (committed : proc.groupExit = some status)
    (child : tid.toProcessId ≠ .namespaceInit)
    (run : FatalStep mid tid.toProcessId status [] false = .next next es)
    (tasks : u.external.tasks = next.external.tasks) (groups : u.external.processes = next.external.processes) :
    ChildKillTransition tid ⟨s, .schedule t, u, es⟩ := by
  obtain ⟨staged, rfl⟩ := child_fatal_step parent child found status [] false run
  apply transition_of_setter_prefix frame rfl
  have taskU (q : Tid) : u.external.task? q = next.external.task? q := by
    simp only [KernelData.task?, tasks]
  have procU (q : ProcessId) : u.external.process? q = next.external.process? q := by
    simp only [KernelData.process?, groups]
  have commit := startGroupExit_commits mid.external found status (mid.external.threadsInOrder tid.toProcessId)
  rw [← staged, ← procU] at commit
  simp only [committed, Option.getD_some] at commit
  have aliveMid : Alive tid mid = false := by
    change ((mid.external.task? tid).any _ && (mid.external.process? tid.toProcessId).any _) = false
    simp [found, committed]
  have aliveU : Alive tid u = false := by
    obtain ⟨q, qAt, qg⟩ := Option.bind_eq_some_iff.mp commit
    change ((u.external.task? tid).any _ && (u.external.process? tid.toProcessId).any _) = false
    simp [qAt, qg]
  constructor
  · intro live
    change Alive tid u = true at live
    rw [aliveU] at live; contradiction
  · intro marked fresh
    exfalso
    change DyingK tid mid = false at fresh
    change DyingK tid u = true at marked
    have notKill : (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.isFatalKill) status = false := by
      change ((mid.external.process? tid.toProcessId).any _ || _) = false at fresh
      simp only [found, committed, Option.any_some, Bool.or_eq_false_iff] at fresh
      cases status with
      | killed sig core => exact fresh.1.1
      | _ => rfl
    have none : DyingK tid next = false := staged_no_first_sigkill tid found status _ staged fresh notKill
    have same : DyingK tid u = DyingK tid next := by
      change ((u.external.process? tid.toProcessId).any _ || (u.external.task? tid).any _) =
        ((next.external.process? tid.toProcessId).any _ || (next.external.task? tid).any _)
      rw [procU, taskU]
    rw [same, none] at marked
    contradiction
  · intro seen
    change (Alive tid mid && _) = true at seen
    rw [aliveMid] at seen; contradiction
  · intro core prev
    change (mid.external.process? tid.toProcessId).bind Process.groupExit = _ at prev
    rw [found] at prev
    simp only [Option.bind_some, committed] at prev
    change (u.external.process? tid.toProcessId).bind Process.groupExit = _
    rw [commit, prev]

/-- Every accepted schedule is a transition of a retained continuous fork child. -/
theorem schedule_child_transition {hist : List Edge} {s u : KernelState} {t : Tid} {es} {tid : Tid} {p : Process}
    (reach : Reached installed hist s) (mi : MachineInv s)
    (bounds : ∀ q, ContinuousFork hist q → 1 < q.val) (fork : ContinuousFork hist tid)
    (step : Engine.step P s (.schedule t) = .next u es)
    (retained : u.external.process? tid.toProcessId = some p) :
    ChildKillTransition tid ⟨s, .schedule t, u, es⟩ := by
  have post := schedule_step_end mi.pid1.pid1Process step
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨old, oldAt⟩ := Option.isSome_iff_exists.mp (continuous_present reach fork)
  have big := bounds tid fork
  have other : tid ≠ pid1 := by
    intro eq; rw [eq] at big
    have one : pid1.val = 1 := rfl
    omega
  have nonInit : tid.toProcessId ≠ .namespaceInit := fun eq => other (congrArg ProcessId.leaderTid eq)
  have domain := Procs.domain_of_child_group facts other oldAt
  cases post with
  | switched frame =>
    exact (SetterFrame.provenance (h := hist) (e := ⟨s, .schedule t, u, []⟩) frame (by simp)
      (by intro c obs; contradiction)).child tid p fork retained
  | killed frame parent found committed run tasks groups =>
    rename_i mid next pid proc status
    have notInit : pid ≠ .namespaceInit := by
      intro eq
      subst eq
      obtain ⟨g, hg, ge, _, _⟩ := parent.group
      rw [hg] at found
      cases found
      rw [ge] at committed
      cases committed
    obtain ⟨_, sAt, _, _, _⟩ := frame.retained found
    have mem : pid ∈ s.external.processes :=
      Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some sAt)
    have same : pid = tid.toProcessId := by
      rcases domain.group pid mem with init | tracked
      · exact (notInit init).elim
      · simpa using tracked
    subst same
    exact killed_transition frame parent found committed nonInit run tasks groups
  | delivered frame parent groups found running uncommitted run =>
    rename_i mid task intr
    have tasksS := frame.tasks t
    rw [found] at tasksS
    cases sAt : s.external.task? t with
    | none => rw [sAt] at tasksS; cases tasksS
    | some t0 =>
      rw [sAt] at tasksS
      have view : taskSignalView task = taskSignalView t0 := (Option.some.inj tasksS)
      have procEq : task.process = t0.process := congrArg Prod.fst view
      by_cases isPid1 : t = pid1
      · subst isPid1
        obtain ⟨pending, wake, _⟩ := mi.pid1.pid1Quiet.task t0 sAt
        have q1 : task.pendingSignals = t0.pendingSignals := congrArg (fun v => v.2.2.1) view
        have q2 : task.sharedSignalWake = t0.sharedSignalWake := congrArg (fun v => v.2.2.2.1) view
        have off : task.signalPending = false := by
          simp [Task.signalPending, Task.unblockedSignals, q1, q2, pending, wake]
        obtain ⟨rfl, groupsU, rowU⟩ := quiet_deliver_other (Ne.symm other) found off run
        have uAt : u.external.process? tid.toProcessId = s.external.process? tid.toProcessId := by
          simp only [KernelData.process?, groupsU, groups]
        apply transition_of_retained_views retained (uAt ▸ retained) ?_ rfl (by simp)
        rw [rowU]; exact frame.tasks tid
      · have mem : t ∈ s.external.tasks :=
          Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some sAt)
        have same : t = tid := by
          rcases domain.task t mem with h1 | h2
          · exact (isPid1 h1).elim
          · simpa using h2
        subst same
        have leaderS := facts.leaders t t0 sAt
        have leader : task.process = t.toProcessId := procEq.trans leaderS
        have sProc : s.external.process? task.process = some old := by rw [leader]; exact oldAt
        have group : mid.external.process? task.process = some old := by
          simp only [KernelData.process?, groups]; exact sProc
        have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr sAt
        have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2 (_, t0) member
        simp only [Bool.and_eq_true] at valid
        have liveS := valid.1.1.1.1.1.2
        change (s.external.process? t0.process).any (·.exitStatus.isNone) = true at liveS
        rw [leaderS, oldAt] at liveS
        have live : old.leaderExitStatus = none :=
          Option.isNone_iff_eq_none.mp ((Procs.exit_isNone old).symm.trans liveS)
        have defaults : ∀ n, (old.action n).ignores n = false → (old.action n).handler = Signal.SIG_DFL := by
          intro n off
          rcases mi.defaultActions _ old oldAt n with dfl | ign
          · exact dfl
          · simp [Signal.Action.ignores, ign] at off
        have unmarked : old.groupExit = none := by simpa [sProc] using uncommitted
        have prior : ActiveSigkillQueuedDying mid :=
          WeakSignalFrame.activeSigkillQueuedDying frame.weak mi.masks.2
        have aliveMid : Alive t mid = true := by
          change ((mid.external.task? t).any _ && (mid.external.process? t.toProcessId).any _) = true
          rw [found, ← leader, group]
          simp [running, unmarked, live, Process.exitStatus]
        have clean : ∀ q st, Event.exit q st ∉ es := by
          rw [deliverSignals_events found group leader other nonInit parent defaults run]; simp
        have onlyChild : ∀ q, ContinuousFork hist q → (u.external.process? q.toProcessId).isSome = true → q = t :=
          fun q born _ => continuous_child_of_domain domain bounds q born (continuous_present reach born)
        have handled := active_child_delivery_provenance (h := hist) (d := .schedule t) prior found group
          leader other nonInit parent live defaults running unmarked onlyChild (fun _ => aliveMid) rfl clean run
        exact transition_of_setter_prefix frame rfl (handled.child t p fork retained)

end ProvableZdr.Gate.Proof.KfSigkill
