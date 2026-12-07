import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Switch

/-!
# Switches around an engine in exit work

`SwitchOther` (in `Switch.lean`) is split further.

- `exitAway`: the engine is selected in exit work and PID 1 is scheduled. PID 1 is parked (its
  settled phases with a live group), so its saved context is installed; the engine's row, the
  groups and the pipes are unchanged. The edge is not selected, and the replay row keeps its source
  (`exitAwaySource`): the solo-paid exit evidence at the new state comes from the old source at
  the engine's own reselection (`exitingProbe`).
- `ExitBack`: a switch to the engine in exit work (named).
- `SwitchSignal`: the remaining switches (named): a target whose group is exiting, or a target
  with a pending signal or an interrupted call.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- Reselecting the selected task in exit work is accepted and changes nothing. -/
theorem exitingProbe {j : KernelState} {tid t w} (current : j.external.current = some tid)
    (row : j.external.task? tid = some t) (phase : t.phase = .exiting w) :
    Engine.step P j (.schedule tid) = .next j [] := by
  obtain ⟨ref,registered,target⟩ := taskAt?_of_task? row
  simp [Engine.step,Engine.schedule,current,registered,target,phase]

/-- The solo-paid exit evidence at a state where the engine is not selected and no child notifies,
from the old source at an accepted schedule of the engine in exit work. The step keeps the
engine's row, the groups and the sink. -/
theorem awayPaid {run past j u solo} (source : NextSource run past j solo)
    (probe : ∀ t w, j.external.task? run.tid = some t → t.phase = .exiting w →
      ∃ v, Engine.step P j (.schedule run.tid) = .next v [])
    (clearU : u.external.notifyingChild = none)
    (task : u.external.task? run.tid = j.external.task? run.tid)
    (groups : u.external.processes = j.external.processes)
    (sink : Llama2c.pipeBytes u run.sink = Llama2c.pipeBytes j run.sink)
    (offU : u.external.current ≠ some run.tid) :
    ∀ last status, run.steps.getLast? = some last →
      past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
      PendingWork run.tid last.after status → ∀ e : Edge, e.before = u → ChildSink.selected run.tid e = true →
      Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status := by
  intro last status hit paid pending e before picked accepted
  cases row : j.external.task? run.tid with
  | none =>
    exact (absentSource (run := run) (past := past) (solo := solo) (task.trans row) clearU).paid
      last status hit paid pending e before picked accepted
  | some t =>
    cases work : t.exitWork with
    | none =>
      have seen : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by
        rw [paid]
        exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
      obtain ⟨x,mem,hit'⟩ := List.mem_flatMap.mp seen
      exact nomatch List.findSome?_eq_none_iff.mp (source.live t row work x mem) _ hit'
    | some w =>
      have ph : t.phase = .exiting w := by
        cases phase : t.phase <;> simp [Task.exitWork,phase] at work
        cases work
        rfl
      obtain ⟨v,sched⟩ := probe t w row ph
      have old := source.paid last status hit paid pending ⟨j,.schedule run.tid,v,[]⟩ rfl
        (by simp [ChildSink.selected]) sched
      subst before
      have atU : e.before.external.task? run.tid = some t := task.trans row
      refine ⟨sink.trans old.sink,.work atU ph ?_,?_⟩
      · intro ans decision
        simp [ChildSink.selected,decision,clearU] at picked
        exact (offU picked).elim
      · intro t' w' found phase
        have same := old.work t' w' (task.symm.trans found) phase
        simpa only [KernelData.process?,groups] using same

/-- The engine in exit work keeps every next-source field across a step that keeps its row, the
groups and the sink and leaves it unselected, given an accepted schedule of it at the old
state. -/
theorem exitAwaySource {run past j u solo t w} (source : NextSource run past j solo)
    (row : j.external.task? run.tid = some t) (phase : t.phase = .exiting w)
    (probe : ∃ v, Engine.step P j (.schedule run.tid) = .next v [])
    (clearU : u.external.notifyingChild = none)
    (task : u.external.task? run.tid = j.external.task? run.tid)
    (groups : u.external.processes = j.external.processes)
    (sink : Llama2c.pipeBytes u run.sink = Llama2c.pipeBytes j run.sink)
    (offU : u.external.current ≠ some run.tid) : NextSource run past u solo := by
  have prior {t'} (found : u.external.task? run.tid = some t') : j.external.task? run.tid = some t' :=
    task.symm.trans found
  have atU {t'} (found : u.external.task? run.tid = some t') : t' = t :=
    Option.some.inj ((prior found).symm.trans row)
  refine ⟨fun t' found => source.live t' (prior found),?_,?_,fun t' entry found => source.waits t' entry (prior found),
    fun t' cause found => source.trap t' cause (prior found),?_,fun t' w' found => source.exitWork t' w' (prior found),
    awayPaid source (fun _ _ _ _ => probe) clearU task groups sink offU,?_,?_⟩
  · intro t' found active
    rw [atU found,phase] at active
    rcases active with nope | ⟨_,nope⟩ | ⟨_,nope⟩ <;> cases nope
  · intro pending
    obtain ⟨_,_,selected⟩ := Contracts.Attempt.ref_task pending
    exact (offU selected).elim
  · intro t' found active
    rw [atU found,phase] at active
    rcases active with nope | ⟨_,nope⟩ <;> cases nope
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live
  · intro t' found live
    rw [atU found] at live
    simp [Task.exitWork,phase] at live

/-- A switch away from a selected task in exit work to a task in one of PID 1's settled phases,
with no pending signal or refresh and a live group: the target is parked, its saved context is
installed, and only its row and the selection change in the kernel. -/
theorem schedule_from_exiting {j u : KernelState} {es c ct w tid target}
    (current : j.external.current = some c) (outgoing : j.external.task? c = some ct)
    (exiting : ct.phase = .exiting w) (other : c ≠ tid) (found : j.external.task? tid = some target)
    (good : GoodPhase target.phase) (signals : target.signalPending = false)
    (notify : target.rseqNotify = false)
    (group : (j.external.process? target.process).bind (·.groupExit) = none)
    (step : Engine.step P j (.schedule tid) = .next u es) :
    es = [] ∧ ∃ ctx, target.phase = .parked ctx ∧
      u = {ctx.installUser j with external :=
        (KernelData.setTask {j.external with current := some tid} tid {target with phase := .user})} := by
  obtain ⟨ref,registered,same⟩ := taskAt?_of_task? found
  subst same
  have ne : (j.external.current == some tid) = false := by
    rw [current]
    simpa using other
  have scheduled : Engine.schedule P j tid = .next u es := by
    simpa only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false] using step
  unfold Engine.schedule at scheduled
  cases ph : ref.task.phase with
  | parked ctx =>
    have pend : ({ref.task with phase := .user} : Task).signalPending = false := signals
    simp [Id.run,registered,ph,group,current,outgoing,exiting,Task.exitWork,other] at scheduled
    rw [VM.deliverSignals_quiet] at scheduled
    · cases scheduled
      exact ⟨rfl,ctx,rfl,rfl⟩
    · simp [task?_setTask,pend]
    · simp [task?_setTask,notify]
  | blocked entry wait =>
    simp [Id.run,registered,ne,ph,group] at scheduled
  | user => simp [Id.run,registered,ne,ph] at scheduled
  | syscall entry => simp [Id.run,registered,ne,ph] at scheduled
  | trapped cause => simp [Id.run,registered,ne,ph] at scheduled
  | starting c a => rw [ph] at good; exact good.elim
  | interrupted entry code => rw [ph] at good; exact good.elim
  | exiting work => rw [ph] at good; exact good.elim
  | exec => rw [ph] at good; exact good.elim

/-- The switch away from the engine in exit work to PID 1. -/
theorem exitAway {h s w u es c ct wk} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (current : s.external.current = some c) (outgoing : s.external.task? c = some ct)
    (exiting : ct.phase = .exiting wk) (other : c ≠ pid1)
    (step : Engine.step P s (.schedule pid1) = .next u es) :
    EngineReplay (h ++ [⟨s,.schedule pid1,u,es⟩]) u := by
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨pt,found,proc,_,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨g,gfound,alive,_,_⟩ := mi.pid1.pid1Process.group
  have group : (s.external.process? pt.process).bind (·.groupExit) = none := by
    rw [proc,gfound]
    simp [alive]
  have settled := mi.pid1.settled pt found
  have signals := mi.pid1.pid1Quiet.not_pending found
  obtain ⟨silent,ctx,parked,rfl⟩ :=
    schedule_from_exiting current outgoing exiting other found settled.phase signals settled.notify group step
  subst silent
  have rowOther (x : Tid) (ne : x ≠ pid1) :
      (KernelData.setTask {s.external with current := some pid1} pid1 {pt with phase := .user}).task? x =
        s.external.task? x := by
    rw [task?_setTask,if_neg (Ne.symm ne)]
    rfl
  have pidRow : (KernelData.setTask {s.external with current := some pid1} pid1
      {pt with phase := .user}).task? pid1 = some {pt with phase := .user} := by
    rw [task?_setTask,if_pos rfl]
  let u : KernelState := {ctx.installUser s with external :=
    (KernelData.setTask {s.external with current := some pid1} pid1 {pt with phase := .user})}
  have work (x : Tid) : (u.external.task? x).map Task.exitWork = (s.external.task? x).map Task.exitWork := by
    by_cases ne : x = pid1
    · subst ne
      change ((KernelData.setTask _ pid1 _).task? pid1).map Task.exitWork = _
      rw [pidRow,found]
      simp [Task.exitWork,parked]
    · exact congrArg (Option.map Task.exitWork) (rowOther x ne)
  have procRow (x : Tid) : u.external.process? x.toProcessId = s.external.process? x.toProcessId := rfl
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  have clearU : u.external.notifyingChild = none := facts.noNotification
  let e : Edge := ⟨s,.schedule pid1,u,[]⟩
  have nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := rfl
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl nsm
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStepWith (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · exact fun x win => ignoredCut win (by rfl) (noDeliveryOfWork rfl (work x) (procRow x))
  · exact fun _ => rfl
  · intro x t child row live engine
    have kept : u.external.task? x = s.external.task? x := rowOther x child
    have image : childExecutable u x = childExecutable s x := by
      unfold childExecutable
      rw [kept]
      rfl
    rw [kept] at row
    exact ⟨t,row,live,image.symm.trans engine,unkilled_congr (procRow x),fun _ ctx' ph => ⟨ctx',ph⟩⟩
  · intro x lo picked
    have who : pid1 = x := beq_iff_eq.mp picked
    subst who
    contradiction
  · intro i q run joint b req weights loaded past solo rec cur launch p source
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have engineChild : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    have skip : ChildSink.selected run.tid e = false := by
      show (pid1 == run.tid) = false
      exact beq_false_of_ne (Ne.symm engineChild)
    have unchanged : appendSelected run e = run := by simp [appendSelected,skip]
    rw [unchanged]
    refine ⟨past,solo,p,?_⟩
    have engine : run.tid = c := by
      rcases member outgoing with gate | out
      · exact (other gate).elim
      · rw [cur.2.1] at out
        exact Option.some.inj out
    subst engine
    have offU : u.external.current ≠ some run.tid := fun eq => other (Option.some.inj eq).symm
    exact exitAwaySource source outgoing exiting ⟨s,exitingProbe current outgoing exiting⟩ clearU
      (rowOther run.tid engineChild) rfl rfl offU

/-- A task that is not in exit work carries no exit work. -/
theorem exitWork_eq_none {t : Task} (h : ∀ wk, t.phase ≠ .exiting wk) : t.exitWork = none := by
  unfold Task.exitWork
  cases ph : t.phase with
  | exiting wk => exact (h wk ph).elim
  | _ => rfl

/-- A switch to the engine in exit work (`ExitBack`). -/
def ExitBack : Prop :=
  ∀ {h s w tid u es t wk}, Invariant installed h s w → SourceFacts h s → s.external.current ≠ some tid →
    s.external.task? tid = some t → t.phase = .exiting wk → Engine.step P s (.schedule tid) = .next u es →
    EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u

/-- The switches that are not quiet and involve no task in exit work: the target's group is
exiting (the step runs `killProcessStep`), or the target has a pending signal or an interrupted
call (`SwitchSignal`). -/
def SwitchSignal : Prop :=
  ∀ {h s w tid u es}, Invariant installed h s w → SourceFacts h s → s.external.current ≠ some tid →
    ¬ QuietSwitch s tid → (∀ t, s.external.task? tid = some t → t.exitWork = none) →
    (∀ c ct, s.external.current = some c → s.external.task? c = some ct → ct.exitWork = none) →
    Engine.step P s (.schedule tid) = .next u es → EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u

/-- `SwitchOther` from the switch away from an exiting engine (proved) and the two named rests.
A selected task in exit work is the engine (PID 1 carries no exit work), so the only other task,
the target, is PID 1. -/
theorem switchOther (back : ExitBack) (rest : SwitchSignal) : SwitchOther := by
  intro h s w tid u es inv src other quiet step
  have mi := src.machine
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  by_cases outExit : ∃ c ct wk, s.external.current = some c ∧ s.external.task? c = some ct ∧
      ct.phase = .exiting wk
  · obtain ⟨c,ct,wk,current,outgoing,exiting⟩ := outExit
    have cNot : c ≠ pid1 := by
      rintro rfl
      obtain ⟨pt,found,_,idle,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (found.symm.trans outgoing)
      simp [Task.exitWork,exiting] at idle
    obtain ⟨target,found⟩ : ∃ target, s.external.task? tid = some target := by
      cases row : s.external.task? tid with
      | some t => exact ⟨t,rfl⟩
      | none => rw [VM.engine_schedule_absent row] at step; contradiction
    have isPid1 : tid = pid1 := by
      rcases member found with gate | out
      · exact gate
      · rcases member outgoing with gate' | out'
        · exact (cNot gate').elim
        · rw [out] at out'
          obtain rfl := Option.some.inj out'
          exact (other current).elim
    subst isPid1
    exact exitAway inv src current outgoing exiting cNot step
  · by_cases inExit : ∃ t wk, s.external.task? tid = some t ∧ t.phase = .exiting wk
    · obtain ⟨t,wk,found,exiting⟩ := inExit
      exact back inv src other found exiting step
    · refine rest inv src other quiet ?_ ?_ step
      · exact fun t found => exitWork_eq_none fun wk ph => inExit ⟨t,wk,found,ph⟩
      · exact fun c ct current outgoing => exitWork_eq_none fun wk ph => outExit ⟨c,ct,wk,current,outgoing,ph⟩

/-- `ScheduleSwitch` from its named rests. -/
theorem scheduleSwitchOf (started : EngineStarted) (retry : TrapRetryCore) (core : RunCore)
    (space : EngineSpaceValid) (back : ExitBack) (rest : SwitchSignal) : ScheduleSwitch :=
  scheduleSwitch started retry core space (switchOther back rest)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
