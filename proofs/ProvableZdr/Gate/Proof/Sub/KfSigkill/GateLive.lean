import ProvableZdr.Gate.Proof.Sub.KfSigkill.GateDrain
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Machine.ChildCaseSteps
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ResumeOthers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.Transition
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.Proof.ProcessDomain
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # G1: a running child task has no signal pending (carried)

`GateQuiet s`: if the selected task is not PID 1 and is in the user phase or holds a pending call,
it has no signal pending. It is a carried fact (`SourceFacts.carried`): the boot state selects
PID 1, and each accepted decision keeps it from the source alone.

* Every way a task becomes the selected running task ends in `deliverSignals`, which drains its
  queue (`GateDrain.deliverSignals_live`): the return of every call, the start of a cloned thread,
  and the switch to a parked or interrupted task. A switch to any other task leaves it in a phase
  that is not running (`schedule_quiet`).
* A `run` decision keeps every signal row and the selection (`run_quiet`); a trap ends the group.
* A resume runs while the selected task is in the user phase, for the only other task, PID 1.
  That PID 1's resume leaves the signal rows of the other tasks is the premise
  `Pid1ResumeOthers`.
* `trigger` and `reapExternal` have no accepted step; `network` keeps the tasks and selection.

`pending_quiet_src` is the projection to a pending call; `GateLiveExport.pending_quiet` and
`GateLiveExport.childCallQuiet` state it from `Invariant` alone (in the shapes of `ChildCallQuiet`
and the `ImageFacts` premise). A pending call is always the selected task's
(`PendingSyscall.selected`).
-/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Walk

/-- The phases in which a selected task runs or holds its pending call. -/
def Running (phase : Task.Phase) : Prop := phase = .user ∨ ∃ entry, phase = .syscall entry

theorem Running.exitWork {t : Task} (run : Running t.phase) : t.exitWork = none := by
  rcases run with ph | ⟨_, ph⟩ <;> simp [Task.exitWork, ph]

theorem not_running_of_exitWork {t : Task} (work : t.exitWork.isSome = true) : ¬ Running t.phase :=
  fun run => by rw [run.exitWork] at work; contradiction

/-- The selected task, if it is not PID 1 and is running, has no signal pending. -/
def CurrentQuiet (k : KernelData) : Prop :=
  ∀ c task, k.current = some c → c ≠ pid1 → k.task? c = some task → Running task.phase →
    task.signalPending = false

/-- G1 on a state. -/
def GateQuiet (s : KernelState) : Prop := CurrentQuiet s.external

namespace CurrentQuiet

theorem of_none {k : KernelData} (none_ : k.current = none) : CurrentQuiet k := by
  intro c task sel; rw [none_] at sel; cases sel

theorem idle {k : KernelData} {c : Tid} {task : Task} (sel : k.current = some c)
    (found : k.task? c = some task) (idle : ¬ Running task.phase) : CurrentQuiet k := by
  intro c' task' sel' _ found' run
  cases Option.some.inj (sel.symm.trans sel')
  cases Option.some.inj (found.symm.trans found')
  exact (idle run).elim

theorem absent {k : KernelData} {c : Tid} (sel : k.current = some c) (found : k.task? c = none) :
    CurrentQuiet k := by
  intro c' task' sel' _ found' _
  cases Option.some.inj (sel.symm.trans sel')
  rw [found] at found'; cases found'

theorem delivered {k u : KernelData} {tid : Tid} {task : Task} (sel : k.current = some tid)
    (d : Delivered k u tid task) : CurrentQuiet u := by
  rcases d with none_ | ⟨cur, _, _, t, at_, quiet, _⟩
  · exact of_none none_
  · intro c task' sel' _ found _
    cases Option.some.inj ((cur.trans sel).symm.trans sel')
    cases Option.some.inj (at_.symm.trans found)
    exact quiet

end CurrentQuiet

/-! ## Delivery -/

theorem ready_setTask {k : KernelData} {q : Tid} {old new : Task} (ready : Files.DeliveryReady k)
    (hit : k.task? q = some old) (process : new.process = old.process) :
    Files.DeliveryReady (k.setTask q new) := by
  refine ⟨ready.root, ?_, fun pid p found => ready.actions pid p found⟩
  rw [task?_setTask]
  split
  · rename_i same
    subst same
    rw [Option.map_some, process, ← Option.map_some (f := Task.process), ← hit]
    exact ready.init
  · exact ready.init

theorem ready_current {k : KernelData} (ready : Files.DeliveryReady k) (c : Option Tid) :
    Files.DeliveryReady {k with current := c} :=
  ⟨ready.root, ready.init, fun pid p found => ready.actions pid p found⟩

/-- `deliverSignals` for the selected task leaves the selected task quiet or deselects it. -/
theorem deliver_quiet {s u : KernelState} {tid : Tid} {es out intr}
    (ready : Files.DeliveryReady s.external)
    (rseq : ∀ t, s.external.task? tid = some t → t.rseq = none)
    (sel : s.external.current = some tid)
    (ran : Engine.deliverSignals P s tid es intr = .next u out) : CurrentQuiet u.external := by
  cases found : s.external.task? tid with
  | some task => exact .delivered sel (deliverSignals_live ready found (rseq task found) ran)
  | none =>
    have same : u.external = s.external := by
      unfold Engine.deliverSignals at ran
      simp only [found] at ran
      rw [Files.finish_signal_eq] at ran
      split at ran
      · rename_i n c
        simp only [Rseq.onUserReturn, Rseq.refreshIfNotified,
          show (Engine.settleInterrupted s n c none).external = s.external from rfl, found,
          Option.any_none, Bool.and_false, Bool.false_eq_true, ite_false] at ran
        cases ran; rfl
      · simp only [Rseq.onUserReturn, Rseq.refreshIfNotified, found, Option.any_none,
          Bool.and_false, Bool.false_eq_true, ite_false] at ran
        cases ran; rfl
    rw [same]
    exact .absent sel found

/-! ## Completion of a call or stage -/

/-- `completeSyscall` leaves the selected task quiet or deselects it, given the delivery facts of
the kernel the handler returns. -/
theorem complete_quiet {s u : KernelState} {t : Tid} {r : Syscalls.Result} {es}
    (ready : Files.DeliveryReady r.kernel)
    (rseq : ∀ q x, r.kernel.task? q = some x → x.rseq = none)
    (kept : ∀ context fp, r.outcome ≠ .restores context fp)
    (done : Engine.completeSyscall P s t r = .next u es) : CurrentQuiet u.external := by
  unfold Engine.completeSyscall Rseq.guardTransition at done
  split at done
  case isFalse => cases done
  cases out : r.outcome with
  | returns value =>
    simp only [out] at done
    split at done
    · -- A restart code stops at a gap (the environment's for a clone restart, otherwise a feature gap).
      first | cases done | (exfalso; revert done; (repeat' split) <;> simp; done)
    · cases pend : r.kernel.pendingSyscall? t with
      | none => simp only [pend] at done; cases done
      | some caller =>
        simp only [pend] at done
        obtain ⟨sel, found, _⟩ := pendingSyscall_lookup caller
        refine deliver_quiet ?_ ?_ ?_ done
        · exact ready_setTask (old := caller.task) ready found rfl
        · intro x hit
          simp only [Engine.resumeSyscall, task?_setTask, if_pos rfl] at hit
          cases hit
          exact rseq _ caller.task found
        · exact sel
  | executes entry stack =>
    simp only [out] at done
    split at done
    · rename_i tid caller before sel currentTask _
      split at done
      · cases done
      · have found : r.kernel.task? tid = some caller := by
          simpa [KernelData.currentTask?, sel] using currentTask
        exact deliver_quiet ready (fun x hit => rseq _ _ hit) sel done
    · cases done
  | restores context fp => exact (kept context fp out).elim
  | blocked =>
    simp only [out] at done
    split at done
    · cases done; exact .of_none rfl
    · split at done
      · split at done
        · cases done
        · cases done; exact .of_none rfl
      · cases done
  | exits =>
    simp only [out] at done
    split at done
    · cases done
    · cases done
      rename_i busy
      apply CurrentQuiet.of_none
      cases h : r.kernel.current with
      | none => rfl
      | some _ => simp [h] at busy

/-! ## The start of a cloned thread and the parent notification keep the selection -/

theorem cloneStart_current {k : KernelData} {address answers cpu r}
    (run : Syscalls.run k answers (Syscalls.Clone.start address) cpu = .ok r) :
    r.kernel.current = k.current := by
  have project {v : KernelData} (frame : Procs.MemoryFrame k v) : v.current = k.current := by
    cases frame; rfl
  exact project (KernelFrame.start run).memory

theorem modifyTask_current (k : KernelData) (t : Tid) (f : Task → Task) :
    (k.modifyTask t f).current = k.current := by
  unfold KernelData.modifyTask
  repeat' first | rfl | split

private theorem modifyProcess_current (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    (k.modifyProcess pid f).current = k.current := by
  unfold KernelData.modifyProcess
  repeat' first | rfl | split

private theorem reap_current (k : KernelData) (pid : ProcessId) :
    (k.reapProcess pid).current = k.current := by
  unfold KernelData.reapProcess
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | split

theorem queue_current {k next : KernelData} {pid allocated answers remaining}
    (queued : k.queueParentNotification pid allocated answers = some (next, remaining)) :
    next.current = k.current := by
  unfold KernelData.queueParentNotification at queued
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at queued
  obtain ⟨child, _, status, _, owner, _, task, _, parent, _, leader, _, packet⟩ := queued
  have done (info : Signal.Info) (dumped : Option Bool) (rest : List Syscalls.Answer) :
      let w := (k.wakeForSignal task.process owner Signal.SIGCHLD).1
      let p := w.modifyProcess task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}
      let n := p.modifyProcess pid fun g => {g with coreDumped := dumped}
      (if (parent.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0 then n.reapProcess pid else n, rest) =
        (next, remaining) → next.current = k.current := by
    dsimp only; intro eq
    have first := congrArg Prod.fst eq; dsimp only at first
    have base : (((k.wakeForSignal task.process owner Signal.SIGCHLD).1.modifyProcess
        task.process fun g => {g with sharedPending := g.sharedPending ++ [info]}).modifyProcess
        pid fun g => {g with coreDumped := dumped}).current = k.current := by
      rw [modifyProcess_current, modifyProcess_current, AvoidRel.wakeForSignal_current]
    split at first <;> rw [← first]
    · exact (reap_current _ _).trans base
    · exact base
  split at packet <;> try simp only [Option.bind_some, Option.some.injEq] at packet
  all_goals first | exact done _ _ _ packet | contradiction | skip
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp packet
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | skip
  split at report <;> first | exact done _ _ _ (Option.some.inj report) | contradiction

theorem notify_current {k next : KernelData} {answers es}
    (got : k.notifyParent answers = some (next, es)) : next.current = k.current := by
  unfold KernelData.notifyParent at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at got
  obtain ⟨pid, _, status, _, packet⟩ := got
  cases answers with
  | nil => cases packet
  | cons answer rest =>
    simp only [Option.bind_eq_some_iff] at packet
    obtain ⟨allocated, _, ⟨after, tail⟩, queued, eq⟩ := packet
    cases tail with
    | nil =>
      obtain rfl : ({after with notifyingChild := none} : KernelData) = next :=
        congrArg Prod.fst (Option.some.inj eq)
      exact queue_current (next := after) queued
    | cons => cases eq

/-! ## Reply -/

theorem reply_quiet {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es) : CurrentQuiet u.external := by
  rcases reply_cases (fun tid task found => mi.seccomp tid task found) step with
    ⟨idle, next, got, rfl⟩ | ⟨t, current, call | exit | exec | start⟩
  · exact .of_none ((notify_current got).trans idle)
  · obtain ⟨call, r, pending, ran, done⟩ := call
    obtain ⟨⟨_, ready, kept⟩, _⟩ := KernelFrame.handlerKept mi pending ran
    exact complete_quiet ready (KernelFrame.handler_unregistered mi call ran) kept done
  · obtain ⟨task, work, r, found, phase, ran, done⟩ := exit
    have eff := ChildCases.childReplyExit inv mi current found phase ran
    exact complete_quiet eff.ready eff.rseq eff.kept done
  · obtain ⟨task, r, found, phase, _, _⟩ := exec
    exact (ChildCases.noExecPhase mi found phase).elim
  · obtain ⟨task, context, address, result, found, phase, ran, done⟩ := start
    have eff := ChildCases.childReplyStart inv mi current found phase ran
    refine deliver_quiet (s := {context.installUser s with external := _}) eff.ready
      (fun x hit => eff.rseq _ _ hit) ?_ done
    exact (modifyTask_current _ _ _).trans ((cloneStart_current ran).trans current)

/-! ## Schedule -/

set_option quotPrecheck false in
local notation "FatalStep" => privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep

def ScheduleQuietPost : Step.Result → Prop
  | .next u _ => CurrentQuiet u.external
  | _ => True

/-- What a schedule needs of the kernel before it selects the target. -/
structure SchedPre (t : Tid) (target : Task) (k : KernelData) : Prop where
  found : k.task? t = some target
  ready : Files.DeliveryReady k
  rseq : ∀ q x, k.task? q = some x → x.rseq = none

set_option maxHeartbeats 1200000 in
theorem schedule_quiet_post {s : KernelState} (t : Tid) (quiet : GateQuiet s)
    (ready : Files.DeliveryReady s.external)
    (rseq : ∀ q x, s.external.task? q = some x → x.rseq = none) :
    ScheduleQuietPost (Engine.schedule P s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have target : s.external.task? t = some ref.task := Option.get_mem ref.present
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact quiet | trivial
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
      have tail (k : KernelData) (pre : SchedPre t ref.task k) (i j)
          (idle : i = none → ¬ Running ref.task.phase) : ScheduleQuietPost (finish k i j) := by
        have selFound : ({k with current := some t} : KernelData).task? t = some ref.task := pre.found
        unfold finish
        simp only [Id.run]
        split
        · next work => exact .idle rfl selFound (not_running_of_exitWork (by simpa using work))
        · split
          · next status committed =>
            cases ran : FatalStep {s with external := {k with current := some t}} ref.task.process status [] false with
            | next next events =>
              dsimp only
              obtain ⟨g, _, _, eq⟩ := KernelFrame.fatal_group (ready_current pre.ready _) ran
              split
              · next any =>
                cases hx : next.external.task? t with
                | none => simp [hx] at any
                | some x => exact .idle rfl hx (not_running_of_exitWork (by simpa [hx] using any))
              · exact .of_none (by rw [eq]; rfl)
            | _ => trivial
          · have deliver (mid : KernelState) (intr) (readyM : Files.DeliveryReady mid.external)
                (rseqM : ∀ x, mid.external.task? t = some x → x.rseq = none)
                (selM : mid.external.current = some t) :
                ScheduleQuietPost (Engine.deliverSignals P mid t [] intr) := by
              cases run : Engine.deliverSignals P mid t [] intr with
              | next u out => exact deliver_quiet readyM rseqM selM run
              | _ => trivial
            cases i with
            | none => exact .idle rfl selFound (idle rfl)
            | some c =>
              apply deliver {c.installUser s with
                  external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}} j
                (ready_setTask (ready_current pre.ready _) selFound rfl) ?_ rfl
              intro x hx
              dsimp only at hx
              rw [task?_setTask, ite_eq_left rfl] at hx
              cases hx
              exact pre.rseq t ref.task pre.found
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
      have out (i j) (idle : i = none → ¬ Running ref.task.phase) : ScheduleQuietPost (outgoing i j) := by
        have parked {tid task} (cur : s.external.current = some tid) (found : s.external.task? tid = some task)
            (_phase : task.phase = .user) :
            SchedPre t ref.task (s.external.setTask tid
              {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) := by
          have other : tid ≠ t := by
            intro eq; subst eq; exact current (by simp [cur])
          refine ⟨?_, ready_setTask ready found rfl, ?_⟩
          · rw [task?_setTask, ite_eq_right other]; exact target
          · intro q x hx
            rw [task?_setTask] at hx
            split at hx
            · cases hx; exact rseq _ task found
            · exact rseq q x hx
        unfold outgoing
        simp only [Id.run]
        repeat' first
          | exact tail _ ⟨target, ready, rseq⟩ _ _ idle
          | exact tail _ (parked (by assumption) (by assumption) (by assumption)) _ _ idle
          | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none (fun _ => by simp [Running, ph])
        | (rename_i ctx; exact out (some ctx) none (fun h => by cases h))
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code))
            (fun h => by cases h))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none (fun _ => by simp [Running, ph]))

theorem schedule_quiet {s u : KernelState} {t : Tid} {es} (quiet : GateQuiet s) (mi : MachineInv s)
    (step : Engine.step P s (.schedule t) = .next u es) : CurrentQuiet u.external := by
  have sched : Engine.schedule P s t = .next u es := by
    simp only [Engine.step] at step
    split at step <;> first | contradiction | exact step
  have post := schedule_quiet_post t quiet
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.childCalls.rseq
  rw [sched] at post
  exact post

/-! ## Run -/

theorem signalPending_of_view {a b : Task} (h : taskSignalView a = taskSignalView b) :
    a.signalPending = b.signalPending := by
  simp only [taskSignalView, Prod.mk.injEq] at h
  obtain ⟨_, _, pending, wake, blocked⟩ := h
  simp only [Task.signalPending, Task.unblockedSignals, pending, wake, blocked]

theorem run_user {s u : KernelState} {inputs es} (step : Engine.step P s (.run inputs) = .next u es) :
    ∃ (t : Tid) (task : KernelData.UserExecution s.external t), s.external.current = some t ∧
      s.external.userExecution? t = some task := by
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some t =>
    cases ue : s.external.userExecution? t with
    | none => simp [Engine.step, curr, ue] at step
    | some task => exact ⟨t, task, rfl, ue⟩

theorem run_quiet {s u : KernelState} {inputs es} (quiet : GateQuiet s) (mi : MachineInv s)
    (step : Engine.step P s (.run inputs) = .next u es) : CurrentQuiet u.external := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨t0, owner0, cur0, _⟩ := run_user step
  obtain normal | ⟨tid, owner, mid, trap, ref, _, _, ran, _, _, edge⟩ :=
    Files.run_relation_or_trapped
      (fun k v => (∀ child, Procs.Facts k child → v.current = k.current) ∧ SetterFrame k v)
      (fun i owner ran => ⟨fun child old => (old.attempt platform i owner ran).2,
        ⟨fun q => (attempt_signalFrame platform.signalFrame q i owner ran).symm,
         fun q => by simp only [KernelData.process?, (Files.attempt_processes platform i owner ran).2.1]⟩⟩)
      (fun {k v tid} caller e prior => by
        have found : v.task? tid = some caller.task := Option.get_mem caller.present
        have ph : caller.task.phase = .user := Procs.user_of_isUser caller.user
        refine ⟨fun child old => prior.1 child old, prior.2.trans (setter_setTask (.refl v) found ?_)⟩
        simp [taskSignalView, Task.exitWork, ph]) step
  · intro c task sel ne found _
    rw [normal.1 _ facts] at sel
    have hc : t0 = c := Option.some.inj (cur0.symm.trans sel)
    subst hc
    have present : s.external.task? t0 = some owner0.task := Option.get_mem owner0.present
    have hv := normal.2.tasks t0
    rw [found, present, Option.map_some, Option.map_some] at hv
    rw [signalPending_of_view (Option.some.inj hv)]
    exact quiet t0 owner0.task cur0 ne present (Or.inl (Procs.user_of_isUser owner0.user))
  · obtain ⟨proc, sig, present, other, rfl⟩ := accepted_trap_groupExit mi owner ran ref edge
    exact .of_none rfl

/-! ## Resume -/

/-- A resume runs only while the selected task is away from the resumed one; the selected child
then keeps its signal rows (`Pid1ResumeOthers`, the resumed task being PID 1). -/
theorem resume_quiet {s u : KernelState} {tid answers es} (others : Pid1ResumeOthers)
    (quiet : GateQuiet s) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : CurrentQuiet u.external := by
  obtain ⟨g, m, rtask, entry, wait, _, _, rfound, _, resumed, _, sur⟩ := (KernelFrame.resume mi step).trace
  intro c task sel ne found run
  have cur : s.external.current = some c := resumed.current c sel
  have away : c ≠ tid := by rintro rfl; exact sur.away cur
  obtain ⟨old, ofound, keeps⟩ := resumed.others c task away found
  have hp : tid = pid1 := by
    rcases (KernelFrame.childApart mi ofound ne).2.1 tid rtask rfound with eq | eq
    · exact (away eq.symm).elim
    · exact eq
  subst hp
  have running : Running old.phase := by
    rcases run with ph | ⟨e, ph⟩
    · obtain ⟨old', ofound', _, back⟩ := resumed.tasks c task found
      cases Option.some.inj (ofound.symm.trans ofound')
      exact Or.inl (by first | exact back ph | exact back.1 ph)
    · exact Or.inr ⟨e, keeps.2.2.1 e ph⟩
  obtain ⟨old2, ofound2, view⟩ := (others mi step).1 c task ne found
  cases Option.some.inj (ofound.symm.trans ofound2)
  rw [signalPending_of_view view]
  exact quiet c old cur ne ofound running

/-! ## Network, boot, the carried fact -/

theorem network_quiet {s u : KernelState} {id ev es} (quiet : GateQuiet s)
    (step : Engine.step P s (.network id ev) = .next u es) : CurrentQuiet u.external := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.tasks = s.external.tasks := by
    have h := congrArg (fun z : KernelState => z.external.tasks) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have cur : u.external.current = s.external.current := by
    have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  intro c task sel ne found run
  exact quiet c task (cur ▸ sel) ne (by simpa only [KernelData.task?, tasks] using found) run

theorem gateQuiet_boot {b s} (loaded : sBoot installed gateElf b = some s) : GateQuiet s := by
  intro c task _ ne found _
  have member := Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  exact (ne (by simpa using (ProcessDomain.boot loaded).task c member)).elim

theorem gateQuiet_step (others : Pid1ResumeOthers) {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (quiet : GateQuiet s) (step : Engine.step P s d = .next u es) : GateQuiet u := by
  cases d with
  | schedule t => exact schedule_quiet quiet mi step
  | run i => exact run_quiet quiet mi step
  | reply answers => exact reply_quiet inv mi step
  | resume tid answers => exact resume_quiet others quiet mi step
  | trigger id answers =>
    rw [VM.engine_trigger_unarmed id answers mi.timers.unarmed] at step
    contradiction
  | network id ev => exact network_quiet quiet step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

/-- G1, carried: at every reached source, the selected running child has no signal pending. -/
theorem gateQuiet (others : Pid1ResumeOthers) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : GateQuiet s :=
  SourceFacts.carried (X := fun _ s => GateQuiet s) (fun _ loaded => gateQuiet_boot loaded)
    (fun inv facts old step => gateQuiet_step others inv facts.machine old step) inv src

/-- A pending call is in the syscall phase. -/
theorem pending_running {k : KernelData} {tid : Tid} (ref : KernelData.PendingSyscall k tid) :
    Running ref.task.phase := by
  have p := ref.pending
  change ref.task.phase.syscallEntry?.isSome = true at p
  cases ph : ref.task.phase with
  | syscall e => exact Or.inr ⟨e, rfl⟩
  | _ => rw [ph] at p; simp [Task.Phase.syscallEntry?] at p

/-- The projection to a pending call, from the source facts: a child's pending call has no
signal pending. A pending call is the selected task's (`PendingSyscall.selected`). The form
with `Invariant` alone is `GateLiveExport.pending_quiet`. -/
theorem pending_quiet_src (others : Pid1ResumeOthers) {h s w tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (ref : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1) :
    ref.task.signalPending = false :=
  gateQuiet others inv src tid ref.task ref.selected child (Option.get_mem ref.present)
    (pending_running ref)

end ProvableZdr.Gate.Proof.KfSigkill
