import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Schedule
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SinkPipe
import ProvableZdr.Gate.TraceProofs.ChildSwitchBack

/-!
# Switching the processor between PID 1 and the engine

The pieces of `ScheduleSwitch` for the current replay row:

- `advanceRestore`: the engine is the target and parked. Its saved context is installed
  (`ParkedRestore.of_schedule`), the parked mode becomes the user mode (`childSem_of_restore`),
  and the joint schedule is silent, so the solo machine takes no step.
- `idleSource`: the engine is neither the outgoing nor the target task. The step changes only
  task phases other than the engine's and the selection, so the parked and exited modes and the
  next-source fields carry over. A solo-paid exit uses the old source's evidence at the
  engine schedule that the idle processor admits.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- An existing task's group has no fatal status exactly when it has no committed group exit:
the task tables keep the published status of every existing task's group empty. -/
theorem unkilled_of_live {k : KernelState} {child tid t} (facts : Procs.Facts k.external child)
    (found : k.external.task? tid = some t)
    (live : (k.external.process? t.process).bind (·.groupExit) = none) : Unkilled k tid := by
  have leader : t.process = tid.toProcessId := facts.leaders tid t found
  have valid := facts.tasks
  simp only [KernelData.tasksValid, Bool.and_eq_true] at valid
  have here := List.all_eq_true.mp valid.2 (tid, t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  have status : (k.external.process? t.process).any (·.exitStatus.isNone) = true := here.1.1.1.1.1.2
  unfold Unkilled
  rw [← leader]
  cases group : k.external.process? t.process with
  | none => rw [group] at status; cases status
  | some p =>
    rw [group] at status live
    simp only [Option.any_some, Option.bind_some] at status live ⊢
    simp only [Process.exitStatus, Option.isNone_map] at status ⊢
    simp [live, status]

/-- Restoring the parked engine retains one silent joint schedule and no solo decision. The
restored user mode supplies the sink on both sides of the edge; the parked source pipe agrees. -/
theorem advanceRestore {run joint loaded past j solo u es t ctx}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    (row : j.external.task? run.tid = some t) (parked : t.phase = .parked ctx)
    (signals : t.signalPending = false) (rseq : t.rseqNotify = false)
    (group : (j.external.process? t.process).bind (·.groupExit) = none)
    (other : j.external.current ≠ some run.tid) (clear : j.external.notifyingChild = none)
    (step : Engine.step P j (.schedule run.tid) = .next u es) :
    let updated := {run with steps := run.steps ++ [⟨j,.schedule run.tid,u,es⟩]}
    ProjectionPrefix updated joint loaded updated.steps past solo ∧ NextSource updated past u solo := by
  intro updated
  have back := ParkedRestore.of_schedule other row parked signals rseq group step
  have restored : runSem run (engineSocketView u) solo :=
    childSem_of_restore (source.context t row (.inr (.inl ⟨ctx,parked⟩))) row parked back (repairGrow_of_tables _)
  have active : (u.external.task? run.tid).map Task.phase = some .user := by rw [back.active]; rfl
  have entry := ChildMode.user_entry restored active
  have bytes (pipe : PipeId) : Llama2c.pipeBytes u pipe = Llama2c.pipeBytes j pipe := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?]
    rw [back.tables]
  have sinkU : Llama2c.pipeBytes u run.sink = Llama2c.pipeBytes solo soloPorts.sink := entry.ext.sink
  have clearU : u.external.notifyingChild = none := by rw [back.tables]; exact clear
  have alive : t.exitWork = none := by simp [Task.exitWork,parked]
  have live := source.live t row alive
  have walk := p.advanceSchedule (e := ⟨j,.schedule run.tid,u,es⟩) live ⟨clear,clearU⟩
    (by simp [ChildSink.selected]) step ⟨rfl,back.silent,(bytes run.sink).symm.trans sinkU,sinkU⟩
  have userRow {t'} (found : u.external.task? run.tid = some t') : t'.phase = .user := by
    rw [back.active] at found
    cases found
    rfl
  refine ⟨⟨walk.history,walk.sink,walk.ledger,walk.ends⟩,fun _ _ _ => live,fun _ _ _ => restored,?_,?_,?_,?_,?_,?_,
    fun _ _ _ => (source.sinkPair row alive).jointTables (by rw [back.tables]) (by rw [back.tables]),
    fun _ _ _ => (source.files t row alive).joint (.ofTables (by rw [back.active,row]; rfl)
      (by rw [back.tables]) (by rw [back.tables]) (by rw [back.tables]))⟩
  · intro pending
    obtain ⟨found,ph,_⟩ := Contracts.Attempt.ref_task pending
    rw [userRow found] at ph
    cases ph
  · intro t' entry' found waits
    rw [userRow found] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  · intro t' cause found trap
    rw [userRow found] at trap
    cases trap
  · intro t' found _
    rw [bytes]
    exact source.input t row (.inr ⟨ctx,parked⟩)
  · intro t' w found exiting
    rw [userRow found] at exiting
    cases exiting
  · intro last status _ paid
    have seen : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by
      rw [paid]
      exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
    obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp seen
    exact nomatch List.findSome?_eq_none_iff.mp (live e mem) (.exit run.tid.toProcessId status) hit

/-- The parked observations read the engine's own task row and the tables outside the task
map and the selection. -/
theorem parkedView_tasks {j u : KernelState} {c : Child} {source sink : PipeId} {f : FileContents}
    (tables : u.external = {j.external with tasks := u.external.tasks, current := u.external.current})
    (task : u.external.task? c.tid = j.external.task? c.tid) :
    parkedView (engineSocketView u) c source sink f = parkedView (engineSocketView j) c source sink f := by
  have moved : parkedView (engineSocketView u) c source sink f =
      parkedView (engineSocketView {j with external :=
        {j.external with tasks := u.external.tasks, current := u.external.current}}) c source sink f := by
    rw [← tables]
    rfl
  rw [moved]
  simp only [KernelData.task?] at task
  simp only [parkedView,parkedTables,engineSocketView,withoutNetworkObjects,KernelData.task?,task,
    KernelData.process?,KernelData.space?,KernelData.fileTable?,KernelData.fsContext?,KernelData.pipe?,
    KernelData.pipeHasReader,KernelData.pipeHasWriter]

/-- A step that changes only other tasks' rows, the selection and host-neutral processor fields
keeps every next-source field of an engine that is selected on neither side, given the paid-exit
evidence at the new source. -/
theorem frameSource {run past j u solo} (source : NextSource run past j solo)
    (tables : u.external = {j.external with tasks := u.external.tasks, current := u.external.current})
    (task : u.external.task? run.tid = j.external.task? run.tid)
    (controls : ∀ template, HostControls template u j)
    (offJ : j.external.current ≠ some run.tid) (offU : u.external.current ≠ some run.tid)
    (paid : ∀ last status, run.steps.getLast? = some last →
      past.flatMap Edge.events = run.steps.flatMap Edge.events ++ [.exit run.tid.toProcessId status] →
      PendingWork run.tid last.after status → ∀ e : Edge, e.before = u → ChildSink.selected run.tid e = true →
      Engine.step P e.before e.decision = .next e.after e.events → PendingExitStep run last e status) :
    NextSource run past u solo := by
  have prior {t} (row : u.external.task? run.tid = some t) : j.external.task? run.tid = some t := task ▸ row
  have bytes (pipe : PipeId) : Llama2c.pipeBytes u pipe = Llama2c.pipeBytes j pipe := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?]
    rw [tables]
  have host : u.external.hostFacts = j.external.hostFacts := by rw [tables]
  have backing : u.external.backing = j.external.backing := by rw [tables]
  refine ⟨fun t row => source.live t (prior row),?_,?_,fun t entry row => source.waits t entry (prior row),
    fun t cause row => source.trap t cause (prior row),?_,fun t w row => source.exitWork t w (prior row),paid,
    fun t row live => (source.sinkPair (prior row) live).jointTables (by rw [tables]) (by rw [tables]),
    fun t row live => (source.files t (prior row) live).joint
      (.ofTables (by rw [task]) (by rw [tables]) (by rw [tables]) (by rw [tables]))⟩
  · intro t row active
    cases source.context t (prior row) active with
    | user entry _ => exact (offJ entry.ext.jointSelected).elim
    | syscall _ _ _ rel _ => exact (offJ rel.ext.jointSelected).elim
    | @parked before parked gate c parent ctx template log f child other owned user away view old frame boot ring
        valid entry files hostFacts cursor =>
      have own : u.external.task? c.tid = j.external.task? c.tid := by rw [child]; exact task
      have kept : HostControls template (engineSocketView u).machine parked :=
        (controls_view template u parked).mpr (Eq.trans (controls template) ((controls_view template j parked).mp old))
      refine .parked child other owned user away ((parkedView_tasks tables own).trans view) kept frame boot ring
        valid entry files ?_ ?_
      · change u.external.hostFacts = before.external.hostFacts
        exact host.trans hostFacts
      · change before.external.backing.nextPage ≤ u.external.backing.nextPage
        rw [backing]
        exact cursor
    | exited dying =>
      exact .exited fun t' row' => dying t' (by rw [task_view] at row' ⊢; exact prior row')
  · intro pending
    obtain ⟨_,_,selected⟩ := Contracts.Attempt.ref_task pending
    exact (offU selected).elim
  · intro t row active
    rw [bytes]
    exact source.input t (prior row) active

/-- From an idle processor every selected decision for an exiting engine can be taken as its
schedule, so the old source's paid-exit evidence holds at that schedule. A step that keeps the
engine's row, the groups and the sink, and selects another task, keeps the evidence. -/
theorem idlePaid {run past j u solo} (source : NextSource run past j solo)
    (idle : j.external.current = none) (clear : j.external.notifyingChild = none)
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
      have sched := VM.engine_schedule_exiting j run.tid t w idle clear row ph
      have old := source.paid last status hit paid pending ⟨j,.schedule run.tid,_,[]⟩ rfl
        (by simp [ChildSink.selected]) sched
      subst before
      have atU : e.before.external.task? run.tid = some t := task.trans row
      refine ⟨sink.trans old.sink,.work atU ph ?_,?_⟩
      · intro ans decision
        simp [ChildSink.selected,decision,clearU] at picked
        exact (offU picked).elim
      · intro t' w' found phase
        have same := old.work t' w' (task ▸ found) phase
        simpa only [KernelData.process?,groups] using same

/-- Switching from the engine in user mode to parked PID 1 parks the engine. This is not a
selected edge, so the prefix is unchanged; the user mode at the switch becomes the parked mode,
with the boot controls of the departure (`controls`) and its valid address space (`valid`). -/
theorem parkSource {run past j u solo es t pt saved child}
    (source : NextSource run past j solo) (facts : Procs.Facts j.external child)
    (row : j.external.task? run.tid = some t) (user : t.phase = .user)
    (current : j.external.current = some run.tid) (other : run.tid ≠ pid1)
    (rseq : t.rseq = none) (notify : t.rseqNotify = false)
    (target : j.external.task? pid1 = some pt) (parked : pt.phase = .parked saved)
    (quiet : pt.signalPending = false) (refresh : pt.rseqNotify = false)
    (group : (j.external.process? pt.process).bind (·.groupExit) = none)
    (controls : ∀ template, HostControls template j (Machine.initialState P {}))
    (valid : (LinuxUserProofs.Memory.space j.external).valid = true)
    (step : Engine.step P j (.schedule pid1) = .next u es) :
    NextSource run past u solo := by
  have away := TwoProcessFrame.schedule_user_switch other current row user target parked quiet rseq notify refresh group step
  have open_ := ChildMode.user_entry (source.context t row (.inl user)) (by simp [row,user])
  have entry : ProfileEntry run.tid run.sink soloPorts.sink userReads (LiveFiles run.tid 7) j solo :=
    { open_ with ext := { open_.ext with extra := open_.ext.extra.1 } }
  have files : OpenAgree run.tid j.external solo.external := open_.ext.extra.2
  have holds : t.holdsResources = true := by simp [Task.holdsResources,Task.exitWork,user]
  obtain ⟨⟨proc,procRow⟩,⟨sp,spRow⟩,⟨ft,ftRow⟩,⟨fc,fcRow⟩⟩ := KernelFrame.task_resources facts.tasks row holds
  let c : Child := ⟨run.tid,t,proc,sp,ft,fc⟩
  have owned : c.At j.external := ⟨current,row,facts.leaders run.tid t row,procRow,spRow,ftRow,fcRow⟩
  have cpl : j.CPL = solo.CPL := congrArg (fun cpu : X86.State Unit => cpu.CPL) entry.view
  have ring : solo.CPL = 3 := cpl.symm.trans (entry.user rfl).1
  have host : u.external.hostFacts = j.external.hostFacts := by rw [away.tables]
  have backing : u.external.backing = j.external.backing := by rw [away.tables]
  let template := LinuxUserProofs.Generated.Frame.tmpl0
  have mode : runSem run (engineSocketView u) solo :=
    ChildMode.parked (before := j) (parked := u) (c := c) (template := template) (f := .unknown none)
      rfl other.symm owned user away rfl rfl (LinuxUserProofs.Generated.Frame.generatedControlFrame template) (controls template)
      ring valid entry files host
      (by change j.external.backing.nextPage ≤ u.external.backing.nextPage; rw [backing]; exact Nat.le_refl _)
  have alive : t.exitWork = none := by simp [Task.exitWork,user]
  have live := source.live t row alive
  have parkedRow {t'} (found : u.external.task? run.tid = some t') :
      t'.phase = .parked (Machine.ThreadContext.capture j) := by
    rw [away.parked] at found
    cases found
    rfl
  have bytes (pipe : PipeId) : Llama2c.pipeBytes u pipe = Llama2c.pipeBytes j pipe := by
    simp only [Llama2c.pipeBytes,KernelData.pipe?]
    rw [away.tables]
  refine ⟨fun _ _ _ => live,fun _ _ _ => mode,?_,?_,?_,?_,?_,?_,
    fun _ _ _ => (source.sinkPair row alive).jointTables (by rw [away.tables]) (by rw [away.tables]),
    fun _ _ _ => (source.files t row alive).joint (.ofTables (by rw [away.parked,row]; rfl)
      (by rw [away.tables]) (by rw [away.tables]) (by rw [away.tables]))⟩
  · intro pending
    obtain ⟨_,_,selected⟩ := Contracts.Attempt.ref_task pending
    rw [away.tables] at selected
    exact (other (Option.some.inj selected).symm).elim
  · intro t' entry' found waits
    rw [parkedRow found] at waits
    rcases waits with ⟨_,eq⟩ | ⟨_,eq⟩ <;> cases eq
  · intro t' cause found trap
    rw [parkedRow found] at trap
    cases trap
  · intro t' found _
    rw [bytes]
    exact source.input t row (.inl user)
  · intro t' w found exiting
    rw [parkedRow found] at exiting
    cases exiting
  · intro last status _ paid
    have seen : Event.exit run.tid.toProcessId status ∈ past.flatMap Edge.events := by
      rw [paid]
      exact List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
    obtain ⟨e,mem,hit⟩ := List.mem_flatMap.mp seen
    exact nomatch List.findSome?_eq_none_iff.mp (live e mem) (.exit run.tid.toProcessId status) hit

/-- A switch whose target has no pending signal and meets `ScheduleReady`: the outgoing task is
idle, in user mode or not yet started, and the target is a parked task or a child that has not
started, in a live group. `VM.schedule_next` gives the exact successor. -/
def QuietSwitch (s : KernelState) (tid : Tid) : Prop :=
  (s.external.task? tid).all (fun task => !task.signalPending) = true ∧ VM.ScheduleReady s tid

/-- The engine of a current replay row has a valid address space while it runs in user mode,
as the parked mode records at the switch away (`EngineSpaceValid`). -/
def EngineSpaceValid : Prop :=
  ∀ {h s w i q run joint t}, Invariant installed h s w → SourceFacts h s → Recorded h i q run joint →
    Current h i q run.tid → s.external.current = some run.tid → s.external.task? run.tid = some t →
    t.phase = .user → (LinuxUserProofs.Memory.space s.external).valid = true

/-- The remaining switches: the target has a pending signal or fails `ScheduleReady` (an
exiting, interrupted or blocked target, a target whose group is exiting, or an outgoing task in
exit work) (`SwitchOther`). -/
def SwitchOther : Prop :=
  ∀ {h s w tid u es}, Invariant installed h s w → SourceFacts h s → s.external.current ≠ some tid →
    ¬ QuietSwitch s tid → Engine.step P s (.schedule tid) = .next u es →
    EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u

/-- A quiet switch. Only PID 1 and the outstanding child have tasks, so for the current row the
switch restores the parked engine, parks the running engine for PID 1, or wakes PID 1 from an
idle processor. -/
theorem quietSwitch (started : EngineStarted) (retry : TrapRetryCore) (core : RunCore)
    (space : EngineSpaceValid) {h s w tid u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : s.external.current ≠ some tid) (quiet : QuietSwitch s tid)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u := by
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨silent,shape⟩ := VM.schedule_next quiet.1 quiet.2 step
  rcases shape with ⟨same,_⟩ | ⟨target,kernel,found,_,outgoing,incoming⟩
  · exact (other same).elim
  subst es
  have signals : target.signalPending = false := by
    have all := quiet.1
    rw [found] at all
    simpa using all
  have group : (s.external.process? target.process).bind (·.groupExit) = none := quiet.2.groupExit target found
  -- The frame of the switch.
  have tables : u.external = {s.external with tasks := u.external.tasks, current := some tid} := by
    rcases incoming with ⟨c,a,_,rfl⟩ | ⟨c,_,rfl⟩ <;> cases outgoing <;> rfl
  have selection : u.external.current = some tid := by rw [tables]
  have frame : u.external = {s.external with tasks := u.external.tasks, current := u.external.current} := by
    rw [selection]
    exact tables
  have hostControls (template : Machine.ThreadContext) : HostControls template u s := by
    rcases incoming with ⟨c,a,_,rfl⟩ | ⟨c,_,rfl⟩ <;> rfl
  have kernelRow (x : Tid) (ne : tid ≠ x) : u.external.task? x = kernel.task? x := by
    rcases incoming with ⟨c,a,_,rfl⟩ | ⟨c,_,rfl⟩
    · rfl
    · rw [task?_setTask, if_neg ne]
      rfl
  have targetRow : (∃ c a, target.phase = .starting c a ∧ u.external.task? tid = some target) ∨
      (∃ c, target.phase = .parked c ∧ u.external.task? tid = some {target with phase := .user}) := by
    rcases incoming with ⟨c,a,ph,rfl⟩ | ⟨c,ph,rfl⟩
    · refine .inl ⟨c,a,ph,?_⟩
      rcases outgoing.task? tid with ⟨kept,_⟩ | ⟨_,cur,_⟩
      · exact kept.trans found
      · exact (other cur).elim
    · exact .inr ⟨c,ph,by rw [task?_setTask, if_pos rfl]⟩
  have otherRow (x : Tid) (ne : tid ≠ x) :
      (u.external.task? x = s.external.task? x ∧ (s.external.current = some x →
        ∃ t₀ c a, s.external.task? x = some t₀ ∧ t₀.phase = .starting c a)) ∨
      ∃ t₀, s.external.current = some x ∧ s.external.task? x = some t₀ ∧ t₀.phase = .user ∧ s.CPL = 3 ∧
        u.external.task? x = some {t₀ with phase := .parked (Machine.ThreadContext.capture s)} := by
    rw [kernelRow x ne]
    exact outgoing.task? x
  have rows (x : Tid) : (u.external.task? x).map (fun t => (t.space, t.exitWork, t.process)) =
      (s.external.task? x).map (fun t => (t.space, t.exitWork, t.process)) := by
    by_cases ne : tid = x
    · subst ne
      rcases targetRow with ⟨c,a,ph,row⟩ | ⟨c,ph,row⟩
      · rw [row, found]
      · rw [row, found]
        simp [Task.exitWork, ph]
    · rcases otherRow x ne with ⟨same,_⟩ | ⟨t₀,_,row₀,user,_,row⟩
      · rw [same]
      · rw [row, row₀]
        simp [Task.exitWork, user]
  have groups : u.external.processes = s.external.processes := by rw [tables]
  have spaces : u.external.spaces = s.external.spaces := by rw [tables]
  have procRow (x : Tid) : u.external.process? x.toProcessId = s.external.process? x.toProcessId := by
    simp only [KernelData.process?, groups]
  have work (x : Tid) : (u.external.task? x).map Task.exitWork = (s.external.task? x).map Task.exitWork := by
    have := congrArg (Option.map (fun p => p.2.1)) (rows x)
    simpa only [Option.map_map, Function.comp_def] using this
  have image (x : Tid) : childExecutable u x = childExecutable s x := by
    have sh := rows x
    unfold childExecutable
    cases rowU : u.external.task? x with
    | none =>
      cases rowS : s.external.task? x with
      | none => rfl
      | some b => rw [rowU, rowS] at sh; cases sh
    | some a =>
      cases rowS : s.external.task? x with
      | none => rw [rowU, rowS] at sh; cases sh
      | some b =>
        rw [rowU, rowS] at sh
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at sh
        simp only [Option.bind_some, KernelData.space?, spaces, sh.1]
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  have clear : s.external.notifyingChild = none := facts.noNotification
  have clearU : u.external.notifyingChild = none := by rw [tables]; exact clear
  -- The replay record.
  let e : Edge := ⟨s,.schedule tid,u,[]⟩
  have nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [tables]
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl nsm
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStepWith (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · exact fun x win => ignoredCut win (by rfl) (noDeliveryOfWork rfl (work x) (procRow x))
  · exact fun _ => rfl
  · intro x t child row live engine
    have sh := rows x
    rw [row] at sh
    cases rowS : s.external.task? x with
    | none => rw [rowS] at sh; cases sh
    | some old =>
      rw [rowS] at sh
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at sh
      refine ⟨old,rfl,sh.2.1.symm.trans live,(image x).symm.trans engine,unkilled_congr (procRow x),?_⟩
      intro dead ctx parked
      by_cases ne : tid = x
      · subst ne
        exact (dead (unkilled_of_live facts found group)).elim
      · rcases otherRow x ne with ⟨same,_⟩ | ⟨t₀,_,row₀,user,_,_⟩
        · rw [same, rowS] at row
          cases row
          exact ⟨ctx,parked⟩
        · rw [rowS] at row₀
          cases row₀
          rw [user] at parked
          cases parked
  · intro x lo picked
    have who : tid = x := beq_iff_eq.mp picked
    subst x
    have child : tid ≠ pid1 := by rintro rfl; contradiction
    exact (member found).resolve_left child
  · intro i q run joint b req weights loaded past solo rec cur launch p source
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have engineChild : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    by_cases same : run.tid = tid
    · subst same
      rcases targetRow with ⟨c,a,ph,_⟩ | ⟨c,ph,_⟩
      · exact (started inv src rec cur found c a ph).elim
      · have rseq := quiet.2.incomingNotify target c found ph other
        have result := advanceRestore p source found ph signals rseq group other clear step
        refine ⟨past,solo,?_⟩
        simpa only [appendSelected,List.filter_cons,List.filter_nil,ChildSink.selected,e,beq_self_eq_true,
          ite_true] using result
    · have skip : ChildSink.selected run.tid e = false := by
        simp [ChildSink.selected,e]
        exact fun eq => same eq.symm
      have unchanged : appendSelected run e = run := by simp [appendSelected,skip]
      rw [unchanged]
      refine ⟨past,solo,p,?_⟩
      have gate : tid = pid1 := by
        rcases member found with gate | out
        · exact gate
        · rw [cur.2.1] at out
          exact (same (Option.some.inj out)).elim
      subst gate
      by_cases running : s.external.current = some run.tid
      · cases outgoing with
        | none idle => rw [idle] at running; cases running
        | @user t₀ task₀ hcur htask huser hcpl =>
          rw [hcur] at running
          cases running
          rcases targetRow with ⟨c,a,ph,_⟩ | ⟨c,ph,_⟩
          · have settled := (mi.pid1.settled target found).phase
            rw [ph] at settled
            exact settled.elim
          · exact parkSource source facts htask huser hcur engineChild (mi.childCalls.rseq _ task₀ htask)
              (mi.childCalls.refresh facts.tasks htask) found ph signals (mi.childCalls.refresh facts.tasks found)
              group (hostControls_source userStep retry core inv src)
              (space inv src rec cur hcur htask huser) step
        | @starting t₀ task₀ c a hcur htask hphase =>
          rw [hcur] at running
          cases running
          exact (started inv src rec cur htask c a hphase).elim
      · have idle : s.external.current = none := by
          cases outgoing with
          | none idle => exact idle
          | @user t₀ task₀ hcur htask _ _ =>
            rcases member htask with gate | out
            · subst gate; exact (other hcur).elim
            · rw [cur.2.1] at out
              cases out
              exact (running hcur).elim
          | @starting t₀ task₀ _ _ hcur htask _ =>
            rcases member htask with gate | out
            · subst gate; exact (other hcur).elim
            · rw [cur.2.1] at out
              cases out
              exact (running hcur).elim
        have task : u.external.task? run.tid = s.external.task? run.tid := by
          rcases otherRow run.tid (fun eq => same eq.symm) with ⟨kept,_⟩ | ⟨_,cur',_⟩
          · exact kept
          · exact (running cur').elim
        have offU : u.external.current ≠ some run.tid := by
          rw [selection]
          exact fun eq => same (Option.some.inj eq).symm
        have sink : Llama2c.pipeBytes u run.sink = Llama2c.pipeBytes s run.sink := by
          simp only [Llama2c.pipeBytes,KernelData.pipe?]
          rw [tables]
        exact frameSource source frame task hostControls running offU
          (idlePaid source idle clear clearU task groups sink offU)

/-- `ScheduleSwitch` from the quiet switches and the named remainder. -/
theorem scheduleSwitch (started : EngineStarted) (retry : TrapRetryCore) (core : RunCore)
    (space : EngineSpaceValid) (rest : SwitchOther) : ScheduleSwitch := by
  intro h s w tid u es inv src other step
  by_cases quiet : QuietSwitch s tid
  · exact quietSwitch started retry core space inv src other quiet step
  · exact rest inv src other quiet step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
