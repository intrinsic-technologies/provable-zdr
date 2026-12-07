import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchKill
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.CurrentImage

/-!
# The switch to the gate child before its exec

A child that has not exec'd the engine has no current record (`currentImage`). If its group is
exiting, the switch starts its exit exactly as for a killed engine (`killedChildSwitch`), whatever
the phase that `Engine.schedule` accepts for it.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

set_option quotPrecheck false in
local notation "KillStep" => privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep

/-- `schedule_to_killed` for every target phase that a group exit accepts: parked, interrupted or
blocked. -/
theorem schedule_to_groupExit {j u : KernelState} {es tid target status}
    (found : j.external.task? tid = some target)
    (phase : (∃ c, target.phase = .parked c) ∨ (∃ e code, target.phase = .interrupted e code) ∨
      (∃ e w, target.phase = .blocked e w))
    (live : target.exitWork = none)
    (other : j.external.current ≠ some tid) (clear : j.external.notifyingChild = none)
    (group : (j.external.process? target.process).bind (·.groupExit) = some status)
    (good : ∀ o ot, j.external.current = some o → j.external.task? o = some ot →
      GoodPhase ot.phase ∧ ot.rseq.isSome = ot.rseqNotify)
    (step : Engine.step P j (.schedule tid) = .next u es) :
    ∃ kernel next, VM.Outgoing j kernel ∧
      KillStep {j with external := {kernel with current := some tid}} target.process status [] false =
        .next next es ∧ (u = next ∨ u = {next with external.current := some tid}) := by
  obtain ⟨ref,registered,same⟩ := taskAt?_of_task? found
  subst same
  have scheduled : Engine.schedule P j tid = .next u es := by
    simpa only [Engine.step,clear,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false] using step
  unfold Engine.schedule at scheduled
  have ne : (j.external.current == some tid) = false := by simpa using other
  rcases phase with ⟨c,phase⟩ | ⟨en,code,phase⟩ | ⟨en,wt,phase⟩
  all_goals
  cases active : j.external.current with
  | none =>
    simp [Id.run,registered,phase,group,active,live] at scheduled
    cases ran : KillStep {j with external := {j.external with current := some tid}} ref.task.process status [] false with
    | next nx ev =>
      rw [ran] at scheduled
      dsimp only at scheduled
      split at scheduled
      · cases scheduled
        exact ⟨j.external,_,.none active,ran,.inr rfl⟩
      · cases scheduled
        exact ⟨j.external,_,.none active,ran,.inl rfl⟩
    | _ => rw [ran] at scheduled; cases scheduled
  | some o =>
    have sameT : o ≠ tid := fun eq => other (by rw [active,eq])
    cases existsPeer : j.external.task? o with
    | none => simp [Id.run,registered,active,sameT,phase,group,existsPeer] at scheduled
    | some peer =>
      obtain ⟨ph,refresh⟩ := good o peer active existsPeer
      cases running : peer.phase with
      | user =>
        simp [Id.run,registered,active,sameT,phase,existsPeer,running,live,group] at scheduled
        by_cases shadow : (Machine.ThreadContext.capture j).inShadow = true
        · simp [shadow] at scheduled
        by_cases debug : Machine.debugPending j = true
        · simp [shadow,debug] at scheduled
        by_cases ring : j.CPL = 3
        · have ring' : (j.CPL != 3) = false := by simp [ring]
          simp only [shadow,debug,ring',VM.scheduleRefresh_eq refresh,Bool.false_eq_true,ite_false] at scheduled
          rw [if_pos ring] at scheduled
          cases ran : KillStep {j with external := {j.external.setTask o
              {peer with phase := .parked (Machine.ThreadContext.capture j)} with current := some tid}}
              ref.task.process status [] false with
          | next nx ev =>
            rw [ran] at scheduled
            dsimp only at scheduled
            split at scheduled
            · cases scheduled
              exact ⟨_,_,.user active existsPeer running ring,ran,.inr rfl⟩
            · cases scheduled
              exact ⟨_,_,.user active existsPeer running ring,ran,.inl rfl⟩
          | _ => rw [ran] at scheduled; cases scheduled
        · simp [shadow,debug,ring] at scheduled
      | starting c a => rw [running] at ph; exact ph.elim
      | exiting _ => rw [running] at ph; exact ph.elim
      | exec => rw [running] at ph; exact ph.elim
      | interrupted _ _ => rw [running] at ph; exact ph.elim
      | syscall _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
      | trapped _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
      | blocked _ _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
      | parked _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled

/-- The switch to a child whose group is exiting and that has no current record: the step starts
its exit without touching any other row, its window delivers nothing (the group exit was already
recorded), and no current row needs a simulation. -/
theorem killedChildSwitch {h s w tid u es target status}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : s.external.current ≠ some tid) (child : tid ≠ pid1)
    (found : s.external.task? tid = some target) (live : target.exitWork = none)
    (phase : (∃ c, target.phase = .parked c) ∨ (∃ e code, target.phase = .interrupted e code) ∨
      (∃ e w, target.phase = .blocked e w))
    (group : (s.external.process? target.process).bind (·.groupExit) = some status)
    (noCurrent : ∀ {i q run joint}, Recorded h i q run joint → run.tid = tid → ¬ Current h i q tid)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u := by
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨_,facts⟩ := mi.procs
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  have childOut : outstandingChild h = some tid := (member found).resolve_left child
  have good : ∀ o ot, s.external.current = some o → s.external.task? o = some ot →
      GoodPhase ot.phase ∧ ot.rseq.isSome = ot.rseqNotify := by
    intro o ot cur row
    have isPid1 : o = pid1 := by
      rcases member row with gate | out
      · exact gate
      · rw [childOut] at out
        obtain rfl := Option.some.inj out
        exact (other cur).elim
    subst isPid1
    have settled := mi.pid1.settled ot row
    exact ⟨settled.phase,by simp [settled.rseq,settled.notify]⟩
  obtain ⟨kernel,nx,outgoing,ran,which⟩ :=
    schedule_to_groupExit found phase live other facts.noNotification group good step
  have ready0 := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have kernelRow (x : Tid) : (kernel.task? x).map (fun t => (t.process, t.exitWork)) =
      (s.external.task? x).map (fun t => (t.process, t.exitWork)) := by
    rcases outgoing.task? x with ⟨kept,_⟩ | ⟨t₀,_,row₀,user,_,parked⟩
    · rw [kept]
    · rw [parked,row₀]
      simp [Task.exitWork,user]
  have ready : Files.DeliveryReady ({kernel with current := some tid} : KernelData) := by
    refine ⟨?_,?_,?_⟩
    · cases outgoing <;> exact ready0.root
    · have r := congrArg (Option.map Prod.fst) (kernelRow pid1)
      simp only [Option.map_map,Function.comp_def] at r
      change (kernel.task? pid1).map Task.process = _
      rw [r]
      exact ready0.init
    · cases outgoing <;> exact ready0.actions
  obtain ⟨silent,g,_,ext⟩ := killStep_group ready ran
  subst silent
  have leaders : Procs.TaskLeaders ({kernel with current := some tid} : KernelData) := by
    intro x t row
    change kernel.task? x = some t at row
    have r := kernelRow x
    rw [row] at r
    obtain ⟨t0,row0,same⟩ := Option.map_eq_some_iff.mp r.symm
    simp only [Prod.mk.injEq] at same
    rw [← same.1]
    exact facts.leaders x t0 row0
  have targetK : ({kernel with current := some tid} : KernelData).task? tid = some target := by
    change kernel.task? tid = _
    rcases outgoing.task? tid with ⟨kept,_⟩ | ⟨_,cur,_⟩
    · exact kept.trans found
    · exact (other cur).elim
  obtain ⟨⟨t',rowT,exits⟩,others,procs,nsm⟩ := loneGroupStart (proc := g) (status := status) leaders targetK live
  have uTask (x : Tid) : u.external.task? x =
      (VM.startGroupExitMembers {kernel with current := some tid} target.process g status
        (({kernel with current := some tid} : KernelData).threadsInOrder target.process)).task? x := by
    rcases which with rfl | rfl <;> rw [← ext] <;> rfl
  have uProc (q : ProcessId) : u.external.process? q =
      (VM.startGroupExitMembers {kernel with current := some tid} target.process g status
        (({kernel with current := some tid} : KernelData).threadsInOrder target.process)).process? q := by
    rcases which with rfl | rfl <;> rw [← ext] <;> rfl
  have leader : target.process = tid.toProcessId := facts.leaders tid target found
  have work (x : Tid) (ne : x ≠ tid) :
      (u.external.task? x).map Task.exitWork = (s.external.task? x).map Task.exitWork := by
    have r := congrArg (Option.map Prod.snd) (kernelRow x)
    simp only [Option.map_map,Function.comp_def] at r
    rw [uTask,others x ne]
    exact r
  have procRow (x : Tid) (ne : x ≠ tid) :
      u.external.process? x.toProcessId = s.external.process? x.toProcessId := by
    rw [uProc,procs _ (by rw [leader]; exact fun eq => ne (congrArg ProcessId.leaderTid eq))]
    cases outgoing <;> rfl
  let e : Edge := ⟨s,.schedule tid,u,[]⟩
  have requests : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    have : u.external.drivers.nsmRequests = (VM.startGroupExitMembers {kernel with current := some tid} target.process g
        status (({kernel with current := some tid} : KernelData).threadsInOrder target.process)).drivers.nsmRequests := by
      rcases which with rfl | rfl <;> rw [← ext] <;> rfl
    rw [this,nsm]
    cases outgoing <;> rfl
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl requests
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStepWith (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · intro x win
    apply ignoredCut win rfl
    by_cases same : x = tid
    · subst x
      rw [Contracts.Attempt.deliveredKill_def,Contracts.Attempt.stillAlive_def]
      rw [leader] at group
      cases hp : s.external.process? tid.toProcessId with
      | none => rw [hp] at group; cases group
      | some p =>
        rw [hp] at group
        simp only [Option.bind_some] at group
        simp [e,hp,group]
    · exact noDeliveryOfWork rfl (work x same) (procRow x same)
  · exact fun _ => rfl
  · intro x t xnot row liveU engU
    by_cases same : x = tid
    · subst x
      rw [uTask,rowT] at row
      cases row
      simp [liveU] at exits
    · have r := work x same
      rw [row] at r
      obtain ⟨t0,row0,_⟩ := Option.map_eq_some_iff.mp r.symm
      rcases member row0 with gate | out
      · exact (xnot gate).elim
      · rw [childOut] at out
        exact (same (Option.some.inj out).symm).elim
  · intro x _ picked
    have who : tid = x := beq_iff_eq.mp picked
    subst x
    exact childOut
  · intro i q run joint b req weights loaded past solo rec cur launch p source
    have who : run.tid = tid := Option.some.inj (cur.2.1.symm.trans childOut)
    exact (noCurrent rec who (who ▸ cur)).elim

/-- A non-engine child has no current record: a current record's child that has not begun exit
has the engine image (`currentImage`). -/
theorem noCurrentOfImageFromSource (frame : SourceImageFrame) {h s w tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (engine : childExecutable s tid ≠ some 4) :
    ∀ {i q run joint}, Recorded h i q run joint → run.tid = tid → ¬ Current h i q tid := by
  intro i q run joint rec who cur
  subst who
  exact engine (currentImageFromSource frame inv src rec cur found live)

/-- A switch to an interrupted task in a live group with no pending signal: the outgoing user task is
parked, the target becomes runnable and its call is restarted. Nothing is published. -/
theorem schedule_interrupted {j u : KernelState} {es tid target en code}
    (found : j.external.task? tid = some target) (phase : target.phase = .interrupted en code)
    (other : j.external.current ≠ some tid) (clear : j.external.notifyingChild = none)
    (group : (j.external.process? target.process).bind (·.groupExit) = none)
    (signals : target.signalPending = false) (notify : target.rseqNotify = false)
    (good : ∀ o ot, j.external.current = some o → j.external.task? o = some ot →
      GoodPhase ot.phase ∧ ot.rseq.isSome = ot.rseqNotify)
    (step : Engine.step P j (.schedule tid) = .next u es) :
    es = [] ∧ ∃ kernel, VM.Outgoing j kernel ∧
      u.external = ({kernel with current := some tid} : KernelData).setTask tid {target with phase := .user} := by
  obtain ⟨ref,registered,same⟩ := taskAt?_of_task? found
  subst same
  have live : ref.task.exitWork = none := by simp [Task.exitWork,phase]
  have scheduled : Engine.schedule P j tid = .next u es := by
    simpa only [Engine.step,clear,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false] using step
  unfold Engine.schedule at scheduled
  have ne : (j.external.current == some tid) = false := by simpa using other
  obtain ⟨kernel,st,outgoing,atSt,run⟩ : ∃ kernel st, VM.Outgoing j kernel ∧
      st.external = ({kernel with current := some tid} : KernelData).setTask tid {ref.task with phase := .user} ∧
      Engine.deliverSignals P st tid [] (some (en.context.get .rax, code)) = .next u es := by
    cases active : j.external.current with
    | none =>
      simp [Id.run,registered,phase,group,active,live] at scheduled
      exact ⟨_,_,.none active,rfl,scheduled⟩
    | some o =>
      have sameT : o ≠ tid := fun eq => other (by rw [active,eq])
      cases existsPeer : j.external.task? o with
      | none => simp [Id.run,registered,active,sameT,phase,group,existsPeer] at scheduled
      | some peer =>
        obtain ⟨ph,refresh⟩ := good o peer active existsPeer
        cases running : peer.phase with
        | user =>
          simp [Id.run,registered,active,sameT,phase,existsPeer,running,live,group] at scheduled
          by_cases shadow : (Machine.ThreadContext.capture j).inShadow = true
          · simp [shadow] at scheduled
          by_cases debug : Machine.debugPending j = true
          · simp [shadow,debug] at scheduled
          by_cases ring : j.CPL = 3
          · have ring' : (j.CPL != 3) = false := by simp [ring]
            simp only [shadow,debug,ring',VM.scheduleRefresh_eq refresh,Bool.false_eq_true,ite_false] at scheduled
            rw [if_pos ring] at scheduled
            exact ⟨_,_,.user active existsPeer running ring,rfl,scheduled⟩
          · simp [shadow,debug,ring] at scheduled
        | starting c a => rw [running] at ph; exact ph.elim
        | exiting _ => rw [running] at ph; exact ph.elim
        | exec => rw [running] at ph; exact ph.elim
        | interrupted _ _ => rw [running] at ph; exact ph.elim
        | syscall _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
        | trapped _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
        | blocked _ _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
        | parked _ => simp [Id.run,registered,active,sameT,phase,group,existsPeer,running] at scheduled
  have signals' : ({ref.task with phase := .user} : Task).signalPending = false := signals
  have quiet := VM.deliverSignals_quiet (p := P) (s := st) (t := tid)
    (by rw [atSt]; simp [task?_setTask,signals']) (by rw [atSt]; simp [task?_setTask,notify]) []
    (some (en.context.get .rax, code))
  rw [quiet] at run
  cases run
  exact ⟨rfl,kernel,outgoing,atSt⟩

/-- The switch to an interrupted child in a live group, with no pending signal and no current
record: the call restarts, no exit work or group row changes, and the child keeps its image. -/
theorem interruptedChildSwitch {h s w tid u es target en code}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : s.external.current ≠ some tid) (child : tid ≠ pid1)
    (found : s.external.task? tid = some target) (phase : target.phase = .interrupted en code)
    (group : (s.external.process? target.process).bind (·.groupExit) = none)
    (signals : target.signalPending = false) (engine : childExecutable s tid ≠ some 4)
    (noCurrent : ∀ {i q run joint}, Recorded h i q run joint → run.tid = tid → ¬ Current h i q tid)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u := by
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨_,facts⟩ := mi.procs
  have member {x : Tid} {t : Task} (row : s.external.task? x = some t) :
      x = pid1 ∨ outstandingChild h = some x :=
    (inv.endpoint.refined.lifetime.domain.task x
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row))).imp_right Eq.symm
  have childOut : outstandingChild h = some tid := (member found).resolve_left child
  have good : ∀ o ot, s.external.current = some o → s.external.task? o = some ot →
      GoodPhase ot.phase ∧ ot.rseq.isSome = ot.rseqNotify := by
    intro o ot cur row
    have isPid1 : o = pid1 := by
      rcases member row with gate | out
      · exact gate
      · rw [childOut] at out
        obtain rfl := Option.some.inj out
        exact (other cur).elim
    subst isPid1
    have settled := mi.pid1.settled ot row
    exact ⟨settled.phase,by simp [settled.rseq,settled.notify]⟩
  obtain ⟨silent,kernel,outgoing,ext⟩ := schedule_interrupted found phase other facts.noNotification group
    signals (mi.childCalls.refresh facts.tasks found) good step
  subst silent
  have kernelRow (x : Tid) : (kernel.task? x).map (fun t => (t.process, t.exitWork)) =
      (s.external.task? x).map (fun t => (t.process, t.exitWork)) := by
    rcases outgoing.task? x with ⟨kept,_⟩ | ⟨t₀,_,row₀,user,_,parked⟩
    · rw [kept]
    · rw [parked,row₀]
      simp [Task.exitWork,user]
  have uRow (x : Tid) (ne : x ≠ tid) : u.external.task? x = kernel.task? x := by
    rw [ext,task?_setTask,if_neg (Ne.symm ne)]
    rfl
  have uTarget : u.external.task? tid = some {target with phase := .user} := by
    rw [ext,task?_setTask,if_pos rfl]
  have work (x : Tid) :
      (u.external.task? x).map Task.exitWork = (s.external.task? x).map Task.exitWork := by
    by_cases same : x = tid
    · subst x
      rw [uTarget,found]
      simp [Task.exitWork,phase]
    · have r := congrArg (Option.map Prod.snd) (kernelRow x)
      simp only [Option.map_map,Function.comp_def] at r
      rw [uRow x same]
      exact r
  have procRow (x : Tid) : u.external.process? x.toProcessId = s.external.process? x.toProcessId := by
    rw [ext]
    cases outgoing <;> rfl
  have spaces : u.external.spaces = s.external.spaces := by
    rw [ext]
    cases outgoing <;> rfl
  let e : Edge := ⟨s,.schedule tid,u,[]⟩
  have requests : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
    rw [ext]
    cases outgoing <;> rfl
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl requests
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply retainedStepWith (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · exact fun x win => ignoredCut win rfl (noDeliveryOfWork rfl (work x) (procRow x))
  · exact fun _ => rfl
  · intro x t xnot row liveU engU
    by_cases same : x = tid
    · subst x
      change childExecutable u tid = some 4 at engU
      have image : childExecutable u tid = childExecutable s tid := by
        simp only [childExecutable,uTarget,found,Option.bind_some,KernelData.space?,spaces]
      exact (engine (image ▸ engU)).elim
    · have r := work x
      change (u.external.task? x).map Task.exitWork = _ at r
      change u.external.task? x = some t at row
      rw [row] at r
      obtain ⟨t0,row0,_⟩ := Option.map_eq_some_iff.mp r.symm
      rcases member row0 with gate | out
      · exact (xnot gate).elim
      · rw [childOut] at out
        exact (same (Option.some.inj out).symm).elim
  · intro x _ picked
    have who : tid = x := beq_iff_eq.mp picked
    subst x
    exact childOut
  · intro i q run joint b req weights loaded past solo rec cur launch p source
    have who : run.tid = tid := Option.some.inj (cur.2.1.symm.trans childOut)
    exact (noCurrent rec who (who ▸ cur)).elim

/-- A child that has not exec'd the engine, is off the processor, has not begun exit and whose group
is not exiting has no pending signal. Only PID 1 signals the child, with a `SIGKILL` whose `kill`
commits the group exit. -/
def GateChildQuiet : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    childExecutable s tid ≠ some 4 → s.external.current ≠ some tid → s.external.task? tid = some t →
    t.exitWork = none → (s.external.process? t.process).bind (·.groupExit) = none → t.signalPending = false

/-- `SwitchGateChild` from the child image frame and `GateChildQuiet`. The child has no current
record (`currentImage`). With its group exiting the switch starts its exit (`killedChildSwitch`);
otherwise it has no pending signal, so a parked child gives a quiet switch and an interrupted one
restarts its call (`interruptedChildSwitch`). -/
theorem switchGateChildOfFromSource (frame : SourceImageFrame) (quiet : GateChildQuiet) : SwitchGateChild := by
  intro h s w tid u es inv src other notQuiet child engine targetLive outLive step
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨target,found⟩ : ∃ t, s.external.task? tid = some t := by
    cases r : s.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none =>
      exfalso
      have scheduled : Engine.schedule P s tid = .next u es := by
        simpa only [Engine.step,facts.noNotification,Option.isSome_none,Bool.and_false,Bool.false_eq_true,
          ite_false] using step
      unfold Engine.schedule at scheduled
      cases ht : s.external.taskAt? tid with
      | none => simp [Id.run,ht] at scheduled
      | some ref =>
        have present : s.external.task? tid = some ref.task := Option.get_mem ref.present
        rw [r] at present
        cases present
  have live := targetLive target found
  have noCurrent : ∀ {i q run joint}, Recorded h i q run joint → run.tid = tid → ¬ Current h i q tid :=
    noCurrentOfImageFromSource frame inv src found live engine
  have phases := (schedule_away found other facts.noNotification step).1
  cases g : (s.external.process? target.process).bind (·.groupExit) with
  | some status =>
    have phase : (∃ c, target.phase = .parked c) ∨ (∃ e code, target.phase = .interrupted e code) ∨
        (∃ e w, target.phase = .blocked e w) := by
      rcases phases with pk | it | ⟨c,a,ph⟩ | ⟨wk,ph⟩ | ph | ⟨e,wt,ph,_⟩
      · exact .inl pk
      · exact .inr (.inl it)
      · exact (src.extra.prefixRest.noStarting _ _ c a found ph).elim
      · simp [Task.exitWork,ph] at live
      · exact (facts.noExec_of_empty mi.childCalls.gate.noExec found ph).elim
      · exact .inr (.inr ⟨e,wt,ph⟩)
    exact killedChildSwitch inv src other child found live phase g noCurrent step
  | none =>
    have signals := quiet inv src child engine other found live g
    rcases phases with pk | ⟨en,code,ph⟩ | ⟨c,a,ph⟩ | ⟨wk,ph⟩ | ph | ⟨e,wt,ph,dying⟩
    · exact (notQuiet (quietOf src other found pk live g signals outLive step)).elim
    · exact interruptedChildSwitch inv src other child found ph g signals engine noCurrent step
    · exact (src.extra.prefixRest.noStarting _ _ c a found ph).elim
    · simp [Task.exitWork,ph] at live
    · exact (facts.noExec_of_empty mi.childCalls.gate.noExec found ph).elim
    · rw [g] at dying; cases dying

/-- `AdvanceSchedule` from its remaining facts: `ExitingSink`, `EngineSpaceValid`,
`EngineReleaseFiles` and `GateChildQuiet` (open), with T1p, the image frame and the run
facts already taken by `replayStep`. -/
theorem advanceScheduleOfFromSource (safe : Llama2c.PrefixConfined engineElf) (frame : SourceImageFrame) (retry : TrapRetryCore)
    (core : RunCore) (exitingSink : ExitingSink) (space : EngineSpaceValid) (files : EngineReleaseFiles)
    (quiet : GateChildQuiet) : AdvanceSchedule :=
  advanceSchedule engineStarted exitingSink
    (scheduleSwitchOf engineStarted retry core space
      (exitBack exitingSink (exitBackReady (exitBackRelease files)))
      (switchSignalOf safe (switchGateChildOfFromSource frame quiet)))

end ProvableZdr.Gate.Proof.Extra.EngineReplay
