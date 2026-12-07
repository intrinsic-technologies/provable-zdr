import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalEdges
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentAssembly
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

/-! # `StatusStep` on a reply edge: the assembly

The branches of `reply_cases` (the case structure of the parent's `reply_current_of`):

* an observed call: the handler's status fields and events (`HandlerFamily`, a family hypothesis
  here), then completion (`completeSyscall_good`) with `Procs.TaskLeaders` at the handler's kernel
  (`Fields.Pid1.replyHandler`). PID 1's `fork` does not occur (the edge would observe it);
* an exit stage: the stage's status fields and events (`ExitStageFamily`, a family hypothesis
  here); the stage ends in `.exits`, so completion keeps the kernel;
* the exec completion does not occur (`noExecPhase`); an idle reply does not occur (no
  notification is pending);
* a child start: closed here.

Only an observed `execve` of the child can die in the loader (`HandlerLoader`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Contracts.Attempt

/-- The child's `execve` dies in the loader in the handler run `r` of the pending call (number
`nr`) of `t`. -/
def HandlerLoader (tid t : Tid) (nr : BitVec 64) (r : Syscalls.Result) : Prop :=
  t = tid ∧ nr = 59 ∧ ∃ file, Event.execLoaderDeath tid.toProcessId file ∈ r.events

/-- The handler of an observed call keeps the child's status fields, a loader death of the child
being allowed by `L`. An exit event of the child ends the caller, which is the child, with a good
status, published unless the group is gone; a loader death leaves the child exiting and does not
execute. -/
def HandlerFamily : Prop :=
  ∀ {h s w answers t} {tid : Tid} {L : Prop} (call : KernelData.PendingSyscall s.external t)
    {r : Syscalls.Result}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    ((Extra.taskResume? s tid).isSome = true → childExecutable s tid ≠ some 4) →
    ProcessDomain s.external (some tid) →
    s.external.current = some t → s.external.pendingSyscall? t = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    (t = pid1 → (Engine.syscallNumber call.entry.context).toNat ≠ 57) →
    (HandlerLoader tid t (Engine.syscallNumber call.entry.context) r → L) →
    ConditionalStep L tid s.external r.kernel ∧
    (∀ st, Event.exit tid.toProcessId st ∈ r.events → r.outcome = .exits ∧ t = tid ∧
      (Good L tid s.external → ConditionalStatus L st ∧
        ((r.kernel.process? tid.toProcessId).isSome = true →
          (r.kernel.process? tid.toProcessId).bind Process.exitStatus = some st))) ∧
    (HandlerLoader tid t (Engine.syscallNumber call.entry.context) r →
      ChildInExitPhase r.kernel tid ∧ ∀ e sp, r.outcome ≠ .executes e sp)

/-- The same handler facts, tracking when a voluntary status may first be installed. -/
def HandlerFamilyWhen (voluntary : Prop) : Prop :=
  ∀ {h s w answers t} {tid : Tid} {L : Prop} (call : KernelData.PendingSyscall s.external t)
    {r : Syscalls.Result}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    ((Extra.taskResume? s tid).isSome = true → childExecutable s tid ≠ some 4) →
    ProcessDomain s.external (some tid) →
    s.external.current = some t → s.external.pendingSyscall? t = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    (t = pid1 → (Engine.syscallNumber call.entry.context).toNat ≠ 57) →
    (HandlerLoader tid t (Engine.syscallNumber call.entry.context) r → L) →
    (t = tid → Engine.syscallNumber call.entry.context = 231 → voluntary) →
    ConditionalStep ⟨L, voluntary⟩ tid s.external r.kernel ∧
    (∀ st, Event.exit tid.toProcessId st ∈ r.events → r.outcome = .exits ∧ t = tid ∧
      (Good ⟨L, voluntary⟩ tid s.external → ConditionalStatus ⟨L, voluntary⟩ st ∧
        ((r.kernel.process? tid.toProcessId).isSome = true →
          (r.kernel.process? tid.toProcessId).bind Process.exitStatus = some st))) ∧
    (HandlerLoader tid t (Engine.syscallNumber call.entry.context) r →
      ChildInExitPhase r.kernel tid ∧ ∀ e sp, r.outcome ≠ .executes e sp)

/-- An exit stage keeps the child's status fields; an exit event of the child is the child's own,
with a good status, published unless the group is gone. -/
def ExitStageFamily (voluntary : Prop := True) : Prop :=
  ∀ {h s w answers t task work} {tid : Tid} {L : Prop} {r : Syscalls.Result},
    Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    ((Extra.taskResume? s tid).isSome = true → childExecutable s tid ≠ some 4) →
    ProcessDomain s.external (some tid) →
    s.external.current = some t → s.external.task? t = some task → task.phase = .exiting work →
    Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
    ConditionalStep ⟨L, voluntary⟩ tid s.external r.kernel ∧
    (∀ st, Event.exit tid.toProcessId st ∈ r.events → t = tid ∧
      (Good ⟨L, voluntary⟩ tid s.external → ConditionalStatus ⟨L, voluntary⟩ st) ∧
      ((r.kernel.process? tid.toProcessId).isSome = true →
        (r.kernel.process? tid.toProcessId).bind Process.exitStatus = some st))

/-! ## Helpers -/

theorem ConditionalStep.modifyAt {L : ExitConditions} {tid q : Tid} {k : KernelData} {t : Task} (hit : k.task? q = some t)
    (f : Task → Task) (work : (f t).exitWork = t.exitWork)
    (pend : (f t).pendingSignals = t.pendingSignals) : ConditionalStep L tid k (k.modifyTask q f) := by
  refine ConditionalStep.of_views (fun p found => ⟨p, found, rfl, rfl, fun _ m => .inl m⟩) ?_
  intro x found
  rw [task?_modifyTask] at found
  split at found
  · rename_i eq
    subst eq
    rw [hit] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst found
    exact ⟨t, hit, work.symm, fun _ m => .inl (pend ▸ m)⟩
  · exact ⟨x, found, rfl, fun _ m => .inl m⟩

/-- Only a pending call of the child can die in the loader. -/
theorem not_loader_of_phase {s u : KernelState} {answers es} {t tid : Tid} {task : Task}
    (current : s.external.current = some t) (found : s.external.task? t = some task)
    (notSyscall : ∀ entry, task.phase ≠ .syscall entry) :
    ¬ LoaderEdge tid ⟨s, .reply answers, u, es⟩ := by
  rintro ⟨a, pend, file, _, _, _, _⟩
  obtain ⟨sel, present, ph⟩ := pendingSyscall_lookup pend
  have tt : t = tid := Option.some.inj (current.symm.trans sel)
  subst tt
  rw [found] at present
  cases present
  exact notSyscall _ ph

/-- A child's `execve` whose handler does not execute is no exec of the edge. -/
theorem executed_false_of {s u : KernelState} {answers es} {tid : Tid}
    {call : KernelData.PendingSyscall s.external tid} {r : Syscalls.Result}
    (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (n59 : Engine.syscallNumber call.entry.context = 59)
    (notExec : ∀ e sp, r.outcome ≠ .executes e sp) :
    executed ⟨s, .reply answers, u, es⟩ tid = false := by
  obtain ⟨sel, present, ph⟩ := pendingSyscall_lookup call
  rw [n59] at ran
  simp only [executed, Id.run, sel, present, ph, pending, n59, ran]
  cases out : r.outcome
  case executes e sp => exact absurd out (notExec e sp)
  all_goals
    have phaseNe : (Task.Phase.syscall call.entry == Task.Phase.exec) = false := by
      cases h : (Task.Phase.syscall call.entry == Task.Phase.exec)
      · rfl
      · exact absurd (beq_iff_eq.mp h) (by intro x; cases x)
    simp [phaseNe]
    rfl

/-- A task's group is present. -/
theorem present_group {k : KernelData} {c : Option Tid} {t : Tid} {task : Task} (facts : Procs.Facts k c)
    (found : k.task? t = some task) : (k.process? t.toProcessId).isSome = true := by
  obtain ⟨p, hp⟩ := Procs.row_process facts.tasks found
  rw [facts.leaders t task found] at hp
  rw [hp]
  rfl

/-! ## The assembly -/

/-- A reply edge, from the handler and exit-stage families. -/
theorem reply_status_when {voluntary} (handlers : HandlerFamilyWhen voluntary)
    (stages : ExitStageFamily voluntary) : StatusForWhen voluntary fun d => ∃ a, d = .reply a := by
  intro h s w d u es tid L which inv src other gate dom step noFork permits good
  obtain ⟨answers, rfl⟩ := which
  have mi := src.machine
  obtain ⟨child, facts⟩ := mi.procs
  rcases reply_cases mi.seccomp step with ⟨none_, _⟩ | ⟨t, cur, cases⟩
  · exfalso
    have reached : Procs.ReachedFacts s.external child := ⟨facts, facts.noNotification⟩
    rw [reached.idle_reply none_] at step
    contradiction
  rcases cases with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
    ⟨task, _, found, phase, _, _⟩ | ⟨task, ctx, addr, result, found, phase, ran, done_⟩
  · -- an observed call
    have notFork : t = pid1 → (Engine.syscallNumber call.entry.context).toNat ≠ 57 := by
      intro isP n57
      subst isP
      have n : Engine.syscallNumber call.entry.context = 57 := BitVec.eq_of_toNat_eq n57
      obtain ⟨v, _, _, _, seen, _, _⟩ := Extra.ChildTrack.fork_return_rows inv mi pending n step
      exact noFork _ _ seen rfl rfl rfl
    obtain ⟨⟨_, ready, noRestore⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
    have leaders := (Fields.Pid1.replyHandler inv mi call pending ran).leaders
    have events := Extra.EngineReplay.completionEvents ready noRestore done_
    have ldrEdge : HandlerLoader tid t (Engine.syscallNumber call.entry.context) r →
        LoaderEdge tid ⟨s, .reply answers, u, es⟩ := by
      rintro ⟨rfl, n59, file, mem⟩
      exact ⟨answers, call, file, rfl, pending, n59, events ▸ mem⟩
    obtain ⟨hs, hexits, hloader⟩ := handlers (L := L ∨ LoaderEdge tid ⟨s, .reply answers, u, es⟩)
      call inv src other gate dom cur pending ran notFork (fun l => .inr (ldrEdge l)) (by
        intro eq
        subst t
        exact permits call)
    have comp : ConditionalStep ⟨L ∨ LoaderEdge tid ⟨s, .reply answers, u, es⟩, voluntary⟩ tid r.kernel u.external :=
      completeSyscall_good other ready leaders noRestore done_
    refine StatusEdge.of_step (hs.trans comp) good ?_ ?_
    · intro st mem
      rw [events] at mem
      obtain ⟨out, tt, rep⟩ := hexits st mem
      obtain ⟨gs, pub⟩ := rep (good.mono Or.inl)
      obtain ⟨ue, _, _⟩ := completeSyscall_exits out done_
      subst tt
      obtain ⟨_, present, _⟩ := pendingSyscall_lookup call
      refine ⟨gs, ?_, by rw [present]; rfl, present_group facts present⟩
      rw [ue]
      exact pub
    · intro l
      have hl : HandlerLoader tid t (Engine.syscallNumber call.entry.context) r := by
        obtain ⟨a, pend, file, _, found', n59, mem⟩ := l
        obtain ⟨sel, _, _⟩ := pendingSyscall_lookup pend
        have tt : t = tid := Option.some.inj (cur.symm.trans sel)
        subst tt
        rw [pending] at found'
        cases found'
        exact ⟨rfl, n59, file, events ▸ mem⟩
      obtain ⟨ex, notExec⟩ := hloader hl
      refine ⟨comp.exiting (hs.good (good.mono Or.inl)) ex, ?_⟩
      obtain ⟨rfl, n59, _⟩ := hl
      exact executed_false_of pending ran n59 notExec
  · -- an exit stage
    have out := exiting_outcome ran
    obtain ⟨ue, ee, _⟩ := completeSyscall_exits out done_
    obtain ⟨hs, hexits⟩ := stages (L := L ∨ LoaderEdge tid ⟨s, .reply answers, u, es⟩) inv src other
      gate dom cur found phase ran
    have noLoader := not_loader_of_phase (tid := tid) (u := u) (es := es) (answers := answers) cur found
      (fun e h => by rw [phase] at h; cases h)
    refine StatusEdge.of_step (ue ▸ hs) good ?_ (fun l => (noLoader l).elim)
    intro st mem
    rw [ee] at mem
    obtain ⟨tt, gs, pub⟩ := hexits st mem
    subst tt
    refine ⟨gs (good.mono Or.inl), ?_, by rw [found]; rfl, present_group facts found⟩
    rw [ue]
    exact pub
  · exact (ChildCases.noExecPhase mi found phase).elim
  · -- a child start
    obtain ⟨tasks, groups⟩ := StartFields.tables ran
    have readyS := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    have ready : Files.DeliveryReady result.kernel :=
      (Walk.run_action (Walk.cloneStart addr) ran).ready readyS
    have here : result.kernel.task? t = some task := by
      simpa only [KernelData.task?, tasks] using found
    let f := fun (x : Task) => {x with phase := .user}
    have workF : (f task).exitWork = task.exitWork := by simp [f, Task.exitWork, phase]
    have stored : ConditionalStep ⟨L ∨ LoaderEdge tid ⟨s, .reply answers, u, es⟩, voluntary⟩ tid s.external result.kernel :=
      ConditionalStep.tables tasks groups
    have entered : ConditionalStep ⟨L ∨ LoaderEdge tid ⟨s, .reply answers, u, es⟩, voluntary⟩ tid result.kernel
        (result.kernel.modifyTask t f) :=
      ConditionalStep.modifyAt here f workF rfl
    have leadersR : Procs.TaskLeaders result.kernel := Procs.TaskLeaders.of_tables facts.leaders tasks
    have leadT : LeaderT t result.kernel := fun x hx => leadersR t x hx
    have lead : LeaderT tid result.kernel := fun x hx => leadersR tid x hx
    have readyF := ready_modifyTask ready t f (fun _ => rfl)
    have deliver : ConditionalStep ⟨L ∨ LoaderEdge tid ⟨s, .reply answers, u, es⟩, voluntary⟩ tid
        (result.kernel.modifyTask t f) u.external := deliverSignals_good other readyF (leadT.modifyAt here f rfl)
      (lead.modifyAt here f rfl) done_
    have events := Extra.EngineReplay.deliveryEvents readyF done_
    have noLoader := not_loader_of_phase (tid := tid) (u := u) (es := es) (answers := answers) cur found
      (fun e h => by rw [phase] at h; cases h)
    refine StatusEdge.of_step (stored.trans (entered.trans deliver)) good ?_
      (fun l => (noLoader l).elim)
    intro st mem
    rw [events, start_events ran] at mem
    cases mem

theorem reply_status (handlers : HandlerFamily) (stages : ExitStageFamily) :
    StatusFor fun d => ∃ a, d = .reply a := by
  have family : HandlerFamilyWhen True := by
    intro h s w answers t tid L call r inv src other gate dom cur pending ran noFork loader _
    exact handlers call inv src other gate dom cur pending ran noFork loader
  intro h s w d u es tid L which inv src other gate dom step noFork good
  exact reply_status_when family stages which inv src other gate dom step noFork
    (fun _ _ => trivial) good

end ProvableZdr.Gate.Proof.KfSigkill
