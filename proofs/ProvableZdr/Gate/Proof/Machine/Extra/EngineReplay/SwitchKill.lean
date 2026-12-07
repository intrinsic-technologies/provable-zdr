import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchBack
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit

/-!
# The switch to a killed engine

PID 1's accepted `kill` of the parked engine commits its group exit (the delivery edge of
`deadlinePrefix`). The next switch to it runs `killProcessStep`: the engine enters exit work and no
other row changes. Its window is cut, so no row is current and the replay record is retained.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

set_option quotPrecheck false in
local notation "KillStep" => privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep

/-- A switch to a parked task whose group is exiting, from an idle processor or from a task in one
of PID 1's settled phases: the outgoing task is parked if it runs in user mode, and the target's
group starts its exit. -/
theorem schedule_to_killed {j u : KernelState} {es tid target c status}
    (found : j.external.task? tid = some target) (phase : target.phase = .parked c)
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
    | none => simp [Id.run,registered,active,sameT,phase,existsPeer] at scheduled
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
      | syscall _ => simp [Id.run,registered,active,sameT,phase,existsPeer,running] at scheduled
      | trapped _ => simp [Id.run,registered,active,sameT,phase,existsPeer,running] at scheduled
      | blocked _ _ => simp [Id.run,registered,active,sameT,phase,existsPeer,running] at scheduled
      | parked _ => simp [Id.run,registered,active,sameT,phase,existsPeer,running] at scheduled

/-- `KernelFrame.fatal_group` with the step's events: a fatal group exit away from PID 1 publishes
nothing. -/
theorem killStep_group {s u : KernelState} {pid status out}
    (ready : Files.DeliveryReady s.external)
    (ran : KillStep s pid status [] false = .next u out) :
    out = [] ∧ ∃ g, s.external.process? pid = some g ∧
      u.external = VM.startGroupExitMembers s.external pid g status (s.external.threadsInOrder pid) := by
  obtain ⟨g,found,init,ext⟩ := KernelFrame.fatal_group ready ran
  refine ⟨?_,g,found,ext⟩
  obtain ⟨task,tfound,identity⟩ := Option.map_eq_some_iff.mp ready.init
  have permitted : pid.requireNotGlobalInit s.external.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,init]
  rw [Files.fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} ([] ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  rw [fatal_with_peer _ _ found (Procs.fatal_has_peer tfound identity init) permitted] at ran
  cases ran
  rfl

private theorem task?_modProc (k : KernelData) (p : ProcessId) (g : Process → Process) (x : Tid) :
    (k.modifyProcess p g).task? x = k.task? x := rfl

/-- The first stage of a single member's exit: it enters exit work, and no other task row, no other
group row and no NSM request changes. -/
private theorem loneBegin {m : KernelData} {tid task st}
    (lone : m.threadsInOrder task.process = [(tid,task)]) (found : m.task? tid = some task)
    (live : task.exitWork = none) :
    (∃ t', (Syscalls.Exit.beginThread m tid task st false).task? tid = some t' ∧ t'.exitWork.isSome = true) ∧
    (∀ x, x ≠ tid → (Syscalls.Exit.beginThread m tid task st false).task? x = m.task? x) ∧
    (∀ q, q ≠ task.process → (Syscalls.Exit.beginThread m tid task st false).process? q = m.process? q) ∧
    (Syscalls.Exit.beginThread m tid task st false).drivers.nsmRequests = m.drivers.nsmRequests := by
  have keep := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone) lone
    (~~~task.blockedSignals)
  unfold Syscalls.Exit.beginThread
  simp only [live,Option.isSome_none,Bool.false_eq_true,ite_false,Id.run,keep]
  split <;> (try split) <;> refine ⟨?_,?_,?_,rfl⟩
  all_goals try simp only [pure]
  all_goals first
    | (simp [task?_modProc,task?_modifyTask,found,Rseq.clear,Task.exitWork]; done)
    | (intro x ne; simp [task?_modProc,task?_modifyTask,Ne.symm ne]; done)
    | (intro q ne; first | rfl | (rw [Procs.process?_modifyProcess,if_neg (Ne.symm ne)]; rfl))

/-- The group exit of a single-member group from a live member: the member enters exit work, and no
other task row, no other group row and no NSM request changes. -/
theorem loneGroupStart {k : KernelData} {tid task proc status}
    (leaders : Procs.TaskLeaders k) (found : k.task? tid = some task) (live : task.exitWork = none) :
    (∃ t', (VM.startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)).task? tid =
        some t' ∧ t'.exitWork.isSome = true) ∧
    (∀ x, x ≠ tid → (VM.startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)).task? x =
      k.task? x) ∧
    (∀ q, q ≠ task.process →
      (VM.startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)).process? q =
        k.process? q) ∧
    (VM.startGroupExitMembers k task.process proc status (k.threadsInOrder task.process)).drivers.nsmRequests =
      k.drivers.nsmRequests := by
  have lone := Procs.ExitGroupCall.members leaders found
  rw [lone]
  let marked : KernelData := ({k with pendingExecs := (k.pendingExecs.filter fun t _ =>
      !(k.task? t).any (fun (member : Task) => member.process == task.process))} : KernelData).modifyProcess
      task.process (fun p => {p with groupExit := some (proc.groupExit.getD status)})
  have eq : VM.startGroupExitMembers k task.process proc status [(tid,task)] =
      {Syscalls.Exit.beginThread marked tid task (proc.groupExit.getD status) false with current := none} := rfl
  have lone' : marked.threadsInOrder task.process = [(tid,task)] := lone
  have found' : marked.task? tid = some task := found
  obtain ⟨a,b,c,d⟩ := loneBegin (st := proc.groupExit.getD status) lone' found' live
  rw [eq]
  refine ⟨a,fun x ne => (b x ne).trans rfl,fun q ne => (c q ne).trans ?_,d⟩
  change (KernelData.modifyProcess _ task.process _).process? q = _
  rw [Procs.process?_modifyProcess,if_neg (Ne.symm ne)]
  rfl

set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

/-- The switch to an engine killed by PID 1. The kill committed its group exit, so no row is
current (`locate`: the window is cut exactly when the group is dying), the engine was parked
(`parked`), and the step starts its exit without touching any other row. -/
theorem killedSwitch {h s w tid u es target}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : s.external.current ≠ some tid) (child : tid ≠ pid1)
    (found : s.external.task? tid = some target) (live : target.exitWork = none)
    (engine : childExecutable s tid = some 4) (dead : ¬ Unkilled s tid)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u := by
  have mi := src.machine
  have held := src.extra.replay
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨c,phase⟩ := held.parked tid target child found live engine dead
  obtain ⟨status,group⟩ : ∃ status, (s.external.process? target.process).bind (·.groupExit) = some status := by
    cases g : (s.external.process? target.process).bind (·.groupExit) with
    | none => exact (dead (unkilled_of_live facts found g)).elim
    | some status => exact ⟨status,rfl⟩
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
    schedule_to_killed found phase live other facts.noNotification group good step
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
    obtain ⟨i',q',run',joint',b',req',weights',loaded',who',rec',active',out',uncut',_,_⟩ :=
      held.locate tid target child found live engine
    have same_i : i = i' := Option.some.inj (cur.1.symm.trans active')
    subst same_i
    have same_q : q = q' := Option.some.inj (rec.attempt.symm.trans rec'.attempt)
    subst same_q
    have cut := cur.2.2
    rw [who] at cut
    exact (dead (uncut'.mpr cut)).elim

/-- An accepted switch to a task other than the current one: the phases `Engine.schedule` admits for
the target and for the outgoing task. -/
theorem schedule_away {j u : KernelState} {es tid target}
    (found : j.external.task? tid = some target) (other : j.external.current ≠ some tid)
    (clear : j.external.notifyingChild = none)
    (step : Engine.step P j (.schedule tid) = .next u es) :
    ((∃ c, target.phase = .parked c) ∨ (∃ e code, target.phase = .interrupted e code) ∨
      (∃ c a, target.phase = .starting c a) ∨ (∃ w, target.phase = .exiting w) ∨ target.phase = .exec ∨
      (∃ e w, target.phase = .blocked e w ∧
        ((j.external.process? target.process).bind (·.groupExit)).isSome = true)) ∧
    (∀ o ot, j.external.current = some o → j.external.task? o = some ot →
      ot.phase = .user ∨ (∃ c a, ot.phase = .starting c a) ∨ (∃ w, ot.phase = .exiting w) ∨
        ot.phase = .exec) := by
  obtain ⟨ref,registered,same⟩ := taskAt?_of_task? found
  subst same
  have scheduled : Engine.schedule P j tid = .next u es := by
    simpa only [Engine.step,clear,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false] using step
  unfold Engine.schedule at scheduled
  have ne : (j.external.current == some tid) = false := by simpa using other
  refine ⟨?_,?_⟩
  · cases ph : ref.task.phase with
    | parked c => exact .inl ⟨c,rfl⟩
    | interrupted e code => exact .inr (.inl ⟨e,code,rfl⟩)
    | starting c a => exact .inr (.inr (.inl ⟨c,a,rfl⟩))
    | exiting w => exact .inr (.inr (.inr (.inl ⟨w,rfl⟩)))
    | exec => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | blocked e w =>
      cases g : (j.external.process? ref.task.process).bind (·.groupExit) with
      | none => simp [Id.run,registered,ne,ph,g] at scheduled
      | some st => exact .inr (.inr (.inr (.inr (.inr ⟨e,w,rfl,rfl⟩))))
    | user => simp [Id.run,registered,ne,ph] at scheduled
    | syscall _ => simp [Id.run,registered,ne,ph] at scheduled
    | trapped _ => simp [Id.run,registered,ne,ph] at scheduled
  · intro o ot cur row
    have sameT : o ≠ tid := fun eq => other (by rw [cur,eq])
    cases oph : ot.phase with
    | user => exact .inl rfl
    | starting c a => exact .inr (.inl ⟨c,a,rfl⟩)
    | exiting w => exact .inr (.inr (.inl ⟨w,rfl⟩))
    | exec => exact .inr (.inr (.inr rfl))
    | parked _ =>
      exfalso
      cases ph : ref.task.phase <;> simp [Id.run,registered,ne,ph,cur,row,oph,sameT] at scheduled
    | syscall _ =>
      exfalso
      cases ph : ref.task.phase <;> simp [Id.run,registered,ne,ph,cur,row,oph,sameT] at scheduled
    | trapped _ =>
      exfalso
      cases ph : ref.task.phase <;> simp [Id.run,registered,ne,ph,cur,row,oph,sameT] at scheduled
    | blocked _ _ =>
      exfalso
      cases ph : ref.task.phase <;> simp [Id.run,registered,ne,ph,cur,row,oph,sameT] at scheduled
    | interrupted _ _ =>
      exfalso
      cases ph : ref.task.phase <;> simp [Id.run,registered,ne,ph,cur,row,oph,sameT] at scheduled

/-- A switch to a parked target with no pending signal, no exit work and a live group, admitted by
the step: the outgoing task is in user mode or starting (no task is in exit work or exec), and no
task has an rseq registration. -/
theorem quietOf {h s tid u es target} (src : SourceFacts h s)
    (other : s.external.current ≠ some tid) (found : s.external.task? tid = some target)
    (parked : ∃ c, target.phase = .parked c) (live : target.exitWork = none)
    (group : (s.external.process? target.process).bind (·.groupExit) = none)
    (signals : target.signalPending = false)
    (outLive : ∀ c ct, s.external.current = some c → s.external.task? c = some ct → ct.exitWork = none)
    (step : Engine.step P s (.schedule tid) = .next u es) : QuietSwitch s tid := by
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  have shape := (schedule_away found other facts.noNotification step).2
  refine ⟨by simp [found,signals],⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro t row _
    rw [found] at row
    cases row
    exact .inr parked
  · intro o ot cur row _
    rcases shape o ot cur row with user | starting | ⟨wk,ex⟩ | ex
    · exact .inl user
    · exact .inr starting
    · have := outLive o ot cur row
      simp [Task.exitWork,ex] at this
    · exact (facts.noExec_of_empty mi.childCalls.gate.noExec row ex).elim
  · intro t row
    rw [found] at row
    cases row
    exact live
  · intro t row
    rw [found] at row
    cases row
    exact group
  · intro t c row _ _
    exact mi.childCalls.refresh facts.tasks row
  · intro o ot _ row _ _
    rw [mi.childCalls.rseq _ _ row,mi.childCalls.refresh facts.tasks row]
    rfl

/-- The switches of `SwitchSignal` to the gate child before its exec: the target's group is exiting,
or it has a pending signal or an interrupted call (`SwitchGateChild`). -/
def SwitchGateChild : Prop :=
  ∀ {h s w tid u es}, Invariant installed h s w → SourceFacts h s → s.external.current ≠ some tid →
    ¬ QuietSwitch s tid → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    (∀ t, s.external.task? tid = some t → t.exitWork = none) →
    (∀ c ct, s.external.current = some c → s.external.task? c = some ct → ct.exitWork = none) →
    Engine.step P s (.schedule tid) = .next u es → EngineReplay (h ++ [⟨s,.schedule tid,u,es⟩]) u

/-- `SwitchSignal` from the killed engine (proved) and the gate child before exec. A switch to PID 1
or to a live engine with no task in exit work is quiet: PID 1 has no pending signal and a live group,
a live engine has no queued `SIGKILL` (`ActiveSigkillQueuedDying`), so no pending signal
(`EngineQuiet`), and is never waiting (T1p, `Engine.prefixSafe` at the wiring). -/
theorem switchSignalOf (safe : Llama2c.PrefixConfined engineElf) (gate : SwitchGateChild) : SwitchSignal := by
  intro h s w tid u es inv src other notQuiet targetLive outLive step
  have mi := src.machine
  have held := src.extra.replay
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
  have phases := (schedule_away found other facts.noNotification step).1
  by_cases root : tid = pid1
  · subst root
    have settled := mi.pid1.settled target found
    obtain ⟨p,atP,groupNone,_,_⟩ := mi.pid1.pid1Process.group
    obtain ⟨_,atT,proc,_,_⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (atT.symm.trans found)
    have group : (s.external.process? target.process).bind (·.groupExit) = none := by
      rw [proc,atP]; exact groupNone
    have parked : ∃ c, target.phase = .parked c := by
      have good := settled.phase
      rcases phases with pk | ⟨e,code,ph⟩ | ⟨c,a,ph⟩ | ⟨wk,ph⟩ | ph | ⟨e,wt,ph,dying⟩
      · exact pk
      all_goals first
        | (rw [ph] at good; exact good.elim)
        | (rw [group] at dying; cases dying)
    exact (notQuiet (quietOf src other found parked live group
      (mi.pid1.pid1Quiet.not_pending found) outLive step)).elim
  by_cases engine : childExecutable s tid = some 4
  · by_cases alive : Unkilled s tid
    · have leader : target.process = tid.toProcessId := facts.leaders tid target found
      obtain ⟨p,atP,clean⟩ : ∃ p, s.external.process? tid.toProcessId = some p ∧
          (p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone) = true := by
        unfold Unkilled at alive
        cases hp : s.external.process? tid.toProcessId with
        | none => rw [hp] at alive; cases alive
        | some p => rw [hp] at alive; exact ⟨p,rfl,alive⟩
      simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at clean
      obtain ⟨⟨groupNone,exitNone⟩,_⟩ := clean
      have group : (s.external.process? target.process).bind (·.groupExit) = none := by
        rw [leader,atP]; exact groupNone
      have parked : ∃ c, target.phase = .parked c := by
        rcases phases with pk | ⟨e,code,ph⟩ | ⟨c,a,ph⟩ | ⟨wk,ph⟩ | ph | ⟨e,wt,ph,dying⟩
        · exact pk
        · exact (noWaiting held safe root found engine e (.inr ⟨code,ph⟩)).elim
        · exact (src.extra.prefixRest.noStarting _ _ c a found ph).elim
        · simp [Task.exitWork,ph] at live
        · exact (facts.noExec_of_empty mi.childCalls.gate.noExec found ph).elim
        · rw [group] at dying; cases dying
      have atProc : s.external.process? target.process = some p := by rw [leader]; exact atP
      have signals : target.signalPending = false := by
        refine mi.childCalls.quiet tid target p root found engine atProc live groupNone ?_
        intro info pending kill
        have dying := mi.masks.2 tid target p found atP live groupNone info pending kill
        change (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.dyingOfKill) tid s = true at dying
        rw [skipped_dying] at dying
        simp [atP,groupNone,exitNone,found,live] at dying
      exact (notQuiet (quietOf src other found parked live group signals outLive step)).elim
    · exact killedSwitch inv src other root found live engine alive step
  · exact gate inv src other notQuiet root engine targetLive outLive step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
