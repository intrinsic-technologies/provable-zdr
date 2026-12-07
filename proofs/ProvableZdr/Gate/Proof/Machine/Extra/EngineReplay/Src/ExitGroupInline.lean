import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloCopies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloFatalStart
import ProvableZdr.Gate.Proof.Machine.Fields.MasksDeparted
import ProvableZdr.Gate.TraceProofs.ResourceRelease
import ProvableZdr.Gate.TraceProofs.SoloFatal

/-!
# `exit_group` inline packets: exact stage results

The inline packet `[.value tid]` of an `exit_group` call runs every exit stage inside the one reply
(`ExitGroupPacket.valueResult`). For the walk (`Src.exitGroupWalk`, G2) both kernels must publish
exactly the caller's exit and keep the sink pipe:
- `soloInline`: the standalone kernel, whose caller is its only task.
- `jointInline`: the joint kernel, given an outside reader of the sink and private, socket-free
  descriptors for the engine's table. The release then is silent (`child_release_sink`), and the
  notify stage publishes directly with no queued child notification.

The stage lemmas copy `ExitGroupPacket.JointStages.finish/notify` and `ExitGroupPacket.soloStages`
and keep the facts those drop: the events, the pipes and the notification slot. `valueHeadOf`
copies the private `valueHeadMap` with the outside-holder check as a hypothesis, so the standalone
side needs no quiet signal queue.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupInline
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls
open ProvableZdr.Gate.FrameProofs Procs Extra.KernelStop
open ExitGroupPacket (ExitCaller)

/-! ## The reply decoder -/

/-- Copy of `EntryProgress.dispatchAt` (private there), at the `exit_group` number. An accepted
reply at a filter-free pending `exit_group` runs the handler and completes the call. -/
theorem groupReplyRuns {k : KernelState} {tid t entry answers u es}
    (current : k.external.current = some tid) (found : k.external.task? tid = some t)
    (phase : t.phase = .syscall entry) (clean : t.seccompFilters = [])
    (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (step : Engine.step P k (.reply answers) = .next u es) :
    ∃ r, Syscalls.execute k.external ExitGroup.number (Engine.syscallArguments entry.context) answers
      (Engine.cpuInfo P) = .ok r ∧ Engine.completeSyscall P k tid r = .next u es := by
  obtain ⟨actual,pending,task,saved⟩ := pendingSyscall?_of current found phase
  have dispatch : Engine.step P k (.reply answers) =
      match Syscalls.execute k.external (Engine.syscallNumber actual.entry.context)
          (Engine.syscallArguments actual.entry.context) answers (Engine.cpuInfo P) with
      | .error why => Step.Result.ofStop (.syscall (Engine.syscallNumber actual.entry.context).toNat) why
      | .ok r => Engine.completeSyscall P k tid r := by
    simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
      Engine.replySyscall,Engine.seccompVerdict,task,clean,saved]
    cases Syscalls.execute k.external (Engine.syscallNumber entry.context) (Engine.syscallArguments entry.context)
      answers (Engine.cpuInfo P) <;> rfl
  rw [dispatch,saved,number] at step
  cases ran : Syscalls.execute k.external ExitGroup.number (Engine.syscallArguments entry.context) answers
      (Engine.cpuInfo P) with
  | error why =>
    rw [ran] at step
    cases why <;> simp [Step.Result.ofStop] at step
  | ok r =>
    rw [ran] at step
    exact ⟨r,rfl,step⟩

/-- Copy of `ExitGroupPacket.valueHeadMap` (private there). The outside-holder check after the
commit is a hypothesis in place of the quiet signal queue and separate spaces. -/
theorem valueHeadOf {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (rest : List Answer) (cpu : CpuInfo) (entry : SyscallEntry) (phase : task.phase = .syscall entry)
    (positive : 0 < tid.val)
    (outside : (ExitGroupPacket.committed k tid task site.proc (.exited (status.setWidth 8).toNat)).tasks.toList.any
      (fun (_, t) => t.process != task.process && t.holdsResources && t.space == task.space) = false)
    (result : Except Stop (Unit × Context)) (stages : (Exit.runStages tid (clear := some false)).run
      ⟨ExitGroupPacket.committed k tid task site.proc (.exited (status.setWidth 8).toNat),rest,[],some [],cpu⟩ = result) :
    (Exit.group status).run ⟨k,.value tid.val :: rest,[],some [],cpu⟩ =
      result.map (fun pair => (.exits,pair.2)) := by
  have holds : task.holdsResources = true := by simp [Task.holdsResources,Task.exitWork,phase]
  have nz : (tid.val == 0) = false := by simp; omega
  have currentTask : k.currentTask? = some task := by simp [KernelData.currentTask?,site.current,site.found]
  simp only [Exit.group,getCurrent,getCurrentTask,site.current,currentTask,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure]
  conv => lhs; arg 2; whnf
  generalize hb : ProcessId.requireNotGlobalInit _ _ = b
  rw [site.init] at hb
  subst hb
  conv => lhs; arg 2; whnf
  dsimp only
  conv => lhs; arg 2; whnf
  simp only [site.group,site.members]
  simp [-BitVec.toNat_setWidth,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
    Exit.YieldChoice.read,Exit.LastHolderChoice.read,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,
    Function.comp_apply,Function.const_apply,readAnswer,set,StateT.set,MonadStateOf.set,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,nz,holds]
  generalize hF : Exit.beginThread _ tid task _ false = F
  have noExternal : F.tasks.toList.any (fun (_, t) =>
      t.process != task.process && t.holdsResources && t.space == task.space) = false := by
    rw [← hF]
    exact outside
  -- lean-x86: the holder's admission is a `dite` inside `LastHolderChoice.read`.
  rw [dif_pos (by simp [noExternal,holds,Nat.pos_iff_ne_zero.mp positive])]
  simp only [StateT.bind,StateT.pure,pure,Except.pure,bne_self_eq_false]
  change ExitGroupPacket.committed k tid task site.proc (.exited (status.setWidth 8).toNat) = F at hF
  rw [hF] at stages
  dsimp only [StateT.run] at stages
  rw [stages]
  cases result with
  | error e => rfl
  | ok pair =>
    have skip (id : Tid) : ¬ (id ≠ tid ∧ tid = id) := fun h => h.1 h.2.symm
    have skipped (xs : List (Tid × Task)) :
        (forIn xs PUnit.unit (fun _ _ => pure (.yield PUnit.unit)) : SysM PUnit) = pure PUnit.unit := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa only [List.forIn_cons,pure_bind] using ih
    simp [skip]
    have eq := skipped F.tasks.toList
    dsimp only [pure] at eq
    rw [eq]; rfl

/-- Copy of `ExitGroupPacket.valueResult` over `valueHeadOf`: completed stages give the handler's
exact result. -/
theorem executeOk {k tid task} (site : ExitCaller k tid task) (raw : RawArguments) (cpu : CpuInfo)
    (entry : SyscallEntry) (phase : task.phase = .syscall entry) (positive : 0 < tid.val)
    (outside : (ExitGroupPacket.committed k tid task site.proc (.exited (raw.arg1.setWidth 8).toNat)).tasks.toList.any
      (fun (_, t) => t.process != task.process && t.holdsResources && t.space == task.space) = false)
    {next events} (stages : (Exit.runStages tid (clear := some false)).run
      ⟨ExitGroupPacket.committed k tid task site.proc (.exited (raw.arg1.setWidth 8).toNat),[],[],some [],cpu⟩ =
      .ok ((),⟨next,[],events,some [],cpu⟩)) :
    Syscalls.execute k ExitGroup.number raw [.value tid.val] cpu = .ok ⟨.exits,next,events⟩ := by
  let body := ExitGroup.execute (raw.arg1.setWidth 32)
  have w : (raw.arg1.setWidth 32).setWidth 8 = raw.arg1.setWidth 8 := by simp
  have stage : (Exit.group (raw.arg1.setWidth 32)).run ⟨k,[.value tid.val],[],some [],cpu⟩ =
      .ok (.exits,⟨next,[],events,some [],cpu⟩) :=
    valueHeadOf site (raw.arg1.setWidth 32) [] cpu entry phase positive (by rw [w]; exact outside)
      (.ok ((),⟨next,[],events,some [],cpu⟩)) (by rw [w]; exact stages)
  have ran := withDriverReleaseOnReturn_run_exits (growingStacks body) _ _
    (growingStacks_run_ok body ⟨k,[.value tid.val],[],none,cpu⟩ _ _ stage)
  change runOutcome k _ (withDriverReleaseOnReturn (growingStacks body)) cpu = _
  simp only [runOutcome,StateT.run] at ran ⊢
  rw [ran]
  rfl

/-- Copy of the gap branch of `ExitGroupPacket.soloValue` over `valueHeadOf`. -/
theorem executeGap {k tid task} (site : ExitCaller k tid task) (raw : RawArguments) (cpu : CpuInfo)
    (entry : SyscallEntry) (phase : task.phase = .syscall entry) (positive : 0 < tid.val)
    (outside : (ExitGroupPacket.committed k tid task site.proc (.exited (raw.arg1.setWidth 8).toNat)).tasks.toList.any
      (fun (_, t) => t.process != task.process && t.holdsResources && t.space == task.space) = false)
    {why} (stages : (Exit.runStages tid (clear := some false)).run
      ⟨ExitGroupPacket.committed k tid task site.proc (.exited (raw.arg1.setWidth 8).toNat),[],[],some [],cpu⟩ =
      .error (.gap why)) :
    Syscalls.execute k ExitGroup.number raw [.value tid.val] cpu = .error (.gap why) := by
  have w : (raw.arg1.setWidth 32).setWidth 8 = raw.arg1.setWidth 8 := by simp
  apply runOutcome_release_error
  apply growingStacks_run_error
  · apply valueHeadOf site (raw.arg1.setWidth 32) [] cpu entry phase positive (by rw [w]; exact outside) (.error _)
    rw [w]; exact stages
  · exact fun _ _ _ _ => nofun

/-! ## The standalone kernel -/

/-- Copy of the private `reparent_fields` in `ProvableZdr.Gate.TraceProofs.SoloFatal`. -/
theorem reparentFields (k : KernelData) (children : List ProcessId) :
    let adopted := k.reparentChildren children none
    adopted.pipes = k.pipes ∧ adopted.tasks = k.tasks := by
  induction children generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons pid tail ih =>
    exact ih (k.modifyProcess pid fun p => {p with parentThread := none, externalParent := some .unknown})

/-- Copy of the published branch of `ExitGroupPacket.soloNotify` (private there), with the pipes. -/
theorem soloNotifyPipes (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some t) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (group : k.process? task.process = some proc) (committed : proc.groupExit = some work.status)
    (ordinary : task.process ≠ .namespaceInit)
    (noParent : lastExitParent task.process t k.namespaceReaper proc.parentThread = none) :
    ∃ dst : KernelData, (Exit.advance work (some false)).run ⟨k,[],[],some [],cpu⟩ =
        .ok (.exits,⟨dst,[],[.exit task.process work.status],some [],cpu⟩) ∧ dst.pipes = k.pipes := by
  let retired := retireExitTask k t task.process
  let ctx : Context := ⟨k,[],[],some [],cpu⟩
  obtain ⟨ns,reaper⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_namespace) k t task.process
  have kept := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire) k t task.process
  obtain ⟨update,frame,lookup⟩ := kept task.process
  let p := update proc
  have entry : retired.process? task.process = some p := by rw [lookup,group]; rfl
  obtain ⟨pp,_,pg,_⟩ := frame proc
  have notInit : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,ordinary]
  have noGlobal : task.process.requireNotGlobalInit retired.hostFacts.nestedPidNamespace = .ok () := ns ▸ notInit
  have empty₀ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty) k t task found alone
  obtain ⟨adopted,q,reparent,empty,foundP,ns',qg,qp⟩ := reparent_last_ordinary retired t task p ctx
    empty₀ entry noGlobal (fun init => (ordinary init).elim)
  have identity := reparent_last retired t task ctx empty₀ (by simp [ordinary])
  have ae := congrArg Prod.fst (Except.ok.inj (reparent.symm.trans identity))
  have pipes : adopted.pipes = k.pipes := by
    rw [show adopted = _ from ae]
    exact (reparentFields retired _).1.trans (retire_task_fields k t task.process).1
  have gone : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans empty)
  have advance := runExitNotify_last k adopted t task q work [] (some []) cpu (some false) current found phase
    stage reparent gone foundP (ns' ▸ noGlobal)
  have status : q.groupExit.getD work.status = work.status := by
    rw [show q.groupExit = some work.status from qg.trans (pg.trans committed)]; rfl
  simp only [status,ite_self] at advance
  rw [finishProcess_last adopted _ q _ _ foundP empty] at advance
  have parent : q.parentThread = lastExitParent task.process t k.namespaceReaper proc.parentThread := by
    simpa only [show p.parentThread = proc.parentThread from pp,
      show retired.namespaceReaper = k.namespaceReaper from reaper] using qp
  simp only [show q.parentThread = none from parent.trans noParent,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte] at advance
  refine ⟨_,advance,?_⟩
  split <;> exact pipes

/-- Copy of `ExitGroupPacket.soloStages` that keeps the published event and the pipes. -/
theorem soloStagesExact {k tid task} (site : ExitCaller k tid task) (status : ExitStatus)
    (cpu : CpuInfo) (one : k.tasks.toList = [(tid,task)]) (source : FatalSource task.phase)
    (ordinary : task.process ≠ .namespaceInit) (robust : task.robustHead = 0)
    (files : TerminalFilesQuiet k task.fileTable) :
    (∃ dst, (Exit.runStages tid (clear := some false)).run
        ⟨ExitGroupPacket.committed k tid task site.proc status,[],[],some [],cpu⟩ =
        .ok ((),⟨dst,[],[.exit task.process (site.proc.groupExit.getD status)],some [],cpu⟩) ∧
      dst.pipes = k.pipes) ∨
    (Exit.runStages tid (clear := some false)).run
        ⟨ExitGroupPacket.committed k tid task site.proc status,[],[],some [],cpu⟩ =
      .error (.gap "missing parent thread of an exiting process") := by
  let k' := ExitGroupPacket.committed k tid task site.proc status
  let marked := {task with
    phase := .exiting (stagedWork site.proc status .enter),
    pendingSignals := [], rseq := none, rseqNotify := false}
  obtain ⟨found,alone,group⟩ := soloGroupStart site.found one source site.group status
  change k'.task? tid = some marked at found
  change k'.tasks.toList = [(tid,marked)] at alone
  change k'.process? task.process = _ at group
  have frame := (KernelFrame.Stored.groupExit k task.process site.proc status [(tid,task)]).fields
  have kpipes : k'.pipes = k.pipes := by have eq := congrArg KernelData.pipes frame; exact eq
  have terminal : TerminalFilesQuiet k' marked.fileTable := trivial
  obtain ⟨dst,fin,cur,row,list,ph,pid,ps,dpipes,stages⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupPacket.soloBeforeNotify) cpu found alone terminal rfl robust (by
        change ((k'.process? task.process).bind _).getD _ = _
        rw [group]; rfl)
  have pg : dst.process? fin.process = some {site.proc with groupExit := some (site.proc.groupExit.getD status)} := by
    rw [pid]; change dst.processes.get? task.process = _
    rw [ps]; exact group
  have off : fin.process ≠ .namespaceInit := pid ▸ ordinary
  cases e : lastExitParent fin.process tid dst.namespaceReaper site.proc.parentThread with
  | none =>
    obtain ⟨out,h,outPipes⟩ := soloNotifyPipes dst tid fin _ _ cpu cur row list ph rfl pg rfl off e
    refine .inl ⟨out,stages.trans (by rw [h,pid]; rfl),outPipes.trans (dpipes.trans kpipes)⟩
  | some parent =>
    obtain ⟨bad,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupPacket.soloNotify) dst tid fin _ _ cpu cur row list ph rfl pg rfl
      (by simp [ProcessId.requireNotGlobalInit,off]) (fun eq => (off eq).elim)
    exact .inr (stages.trans (by rw [bad (by rw [e]; rfl)]; rfl))

/-- The standalone inline packet publishes exactly the caller's exit and keeps every pipe. -/
theorem soloInline {s : KernelState} {tid task entry v ev} (site : ExitCaller s.external tid task)
    (phase : task.phase = .syscall entry) (filters : task.seccompFilters = [])
    (number : Engine.syscallNumber entry.context = ExitGroup.number) (positive : 0 < tid.val)
    (one : s.external.tasks.toList = [(tid,task)]) (ordinary : task.process ≠ .namespaceInit)
    (robust : task.robustHead = 0) (files : TerminalFilesQuiet s.external task.fileTable)
    (step : Engine.step P s (.reply [.value tid.val]) = .next v ev) :
    ev = [.exit task.process
        (site.proc.groupExit.getD (.exited ((Engine.syscallArguments entry.context).arg1.setWidth 8).toNat))] ∧
      v.external.pipes = s.external.pipes := by
  let raw := Engine.syscallArguments entry.context
  let status : ExitStatus := .exited (raw.arg1.setWidth 8).toNat
  obtain ⟨r,ran,done_⟩ := groupReplyRuns site.current site.found phase filters number step
  have outside : (ExitGroupPacket.committed s.external tid task site.proc status).tasks.toList.any
      (fun (_, t) => t.process != task.process && t.holdsResources && t.space == task.space) = false := by
    obtain ⟨_,alone,_⟩ := soloGroupStart site.found one (.inr (.inr ⟨_,phase⟩)) site.group status
    change (ExitGroupPacket.committed s.external tid task site.proc status).tasks.toList = _ at alone
    rw [alone]
    simp
  rcases soloStagesExact site status (Engine.cpuInfo P) one (.inr (.inr ⟨_,phase⟩)) ordinary robust files with
    ⟨dst,stages,pipes⟩ | gap
  · rw [executeOk site raw (Engine.cpuInfo P) entry phase positive outside stages] at ran
    cases ran
    obtain ⟨atV,rfl,_⟩ := completeSyscall_exits rfl done_
    exact ⟨rfl,by rw [atV]; exact pipes⟩
  · rw [executeGap site raw (Engine.cpuInfo P) entry phase positive outside gap] at ran
    cases ran

/-! ## The joint kernel -/

/-- Select a task (`JointStages.select`). -/
def selectAt (k : KernelData) (tid : Tid) := {k with current := some tid}

/-- Move a task to an exit stage (`JointStages.phaseTask`). -/
def stageTask (task : Task) (w : Task.ExitWork) : Task := {task with phase := .exiting w}

/-- One completed stage (`JointStages.park`). -/
def parkAt (k : KernelData) (tid : Tid) (w : Task.ExitWork) : KernelData :=
  {k.modifyTask tid (stageTask · w) with current := none}

theorem parkRow {k tid task} (row : k.task? tid = some task) (w : Task.ExitWork) :
    (parkAt k tid w).task? tid = some (stageTask task w) := by
  change (k.modifyTask tid _).task? tid = _
  simp [LinuxUserProofs.task?_modifyTask,row]

theorem parkOther {k : KernelData} {tid id : Tid} (w : Task.ExitWork) (ne : id ≠ tid) :
    (parkAt k tid w).task? id = k.task? id := by
  change (k.modifyTask tid _).task? id = _
  rw [LinuxUserProofs.task?_modifyTask,if_neg (Ne.symm ne)]

/-- Copy of `JointStages.selectedActive` (private there). -/
theorem selectedActive {k tid task work child} (active : ExitGroupCall.Active child {k with current := none})
    (row : k.task? tid = some task) (phase : task.phase = .exiting work) :
    ExitGroupCall.Active child (selectAt k tid) := by
  apply active.selection (some tid)
  exact active.handler.facts.select (t := tid) (target := task) row
    (fun _ _ eq => by rw [phase] at eq; cases eq) (fun eq => by rw [phase] at eq; cases eq) (by rw [phase]; rfl)

/-- Copy of `JointStages.activeAfter` (private there). -/
theorem activeAfter {c final : Context} {tid task work out child clear nextTask}
    (active : ExitGroupCall.Active child c.kernel) (off : tid ≠ pid1) (selected : c.kernel.current = some tid)
    (row : c.kernel.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run c = .ok (out,final)) (present : final.kernel.task? tid = some nextTask) :
    ExitGroupCall.Active child {final.kernel with current := none} := by
  cases active.stage selected row phase off ran with
  | active h => exact h
  | removed _ gone => exact (Option.some_ne_none _ (present.symm.trans gone)).elim

/-- Copy of `JointStages.notify` that keeps the status, the notification slot and the pipes. -/
theorem notifyExact {ctx : Context} {tid task work child} (active : ExitGroupCall.Active child ctx.kernel)
    (off : tid ≠ pid1) (selected : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify)
    (code : ((ctx.kernel.process? tid.toProcessId).bind (·.groupExit)).getD work.status = work.status) :
    ∃ next, next.current = none ∧ next.task? tid = none ∧ next.notifyingChild = none ∧
      next.pipes = ctx.kernel.pipes ∧
      (Exit.advance work (some false)).run ctx =
        .ok (.exits,{ctx with kernel := next, events := ctx.events ++ [.exit tid.toProcessId work.status]}) := by
  have facts := active.handler.facts
  have leader := facts.leaders tid task found
  obtain ⟨g,group⟩ := row_process facts.tasks found
  rw [leader] at group
  let k := VM.retireExitTask ctx.kernel tid tid.toProcessId
  have ret : Retirement ctx.kernel k tid := Retirement.retire _ _ _ _ found group
  have other : tid.toProcessId ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid eq)
  have atGroup := ret.other .namespaceInit other
  have atInit : k.task? pid1 = ctx.kernel.task? pid1 := by rw [ret.task,ite_eq_right off]
  have tables := ret.rest
  simp only [restView,Prod.mk.injEq] at tables
  have init : Pid1ProcessFacts k := by
    refine ⟨ret.root.trans active.init.rootNamespace,tables.2.2.2.2.2.2.1.trans active.init.reaper,?_,?_⟩
    · rw [atInit]; exact active.init.task
    · rw [atGroup]; exact active.init.group
  have quiet : Cleanup.Pid1SignalsQuiet k :=
    ⟨fun t hit => active.quiet.task t (atInit.symm.trans hit),fun p hit => active.quiet.group p (atGroup.symm.trans hit)⟩
  obtain ⟨_,proc,_,present,_⟩ := ret.group
  obtain ⟨update,frame,lookup⟩ := Src.Copies.ProcessesKept.retire ctx.kernel tid tid.toProcessId tid.toProcessId
  have procEq : proc = update g := by
    have h : (VM.retireExitTask ctx.kernel tid tid.toProcessId).process? tid.toProcessId = some proc := present
    rw [lookup,group] at h
    exact (Option.some.inj h).symm
  have status : proc.groupExit.getD work.status = work.status := by
    rw [procEq,(frame g).2.2.1]
    simpa only [group,Option.bind_some] using code
  obtain ⟨next,finish,shape⟩ := finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) ret facts.parents)
    init quiet (fun p hit => active.handler.ready.actions .namespaceInit p (atGroup.symm.trans hit) _)
    other present (proc.groupExit.getD work.status) work.status
  have removed := ret.finish_removed facts active.init active.quiet active.handler.ready.actions off
    active.handler.empty finish
  have pipes : next.pipes = ctx.kernel.pipes :=
    (finish_process_pipes finish).trans (retire_task_fields ctx.kernel tid tid.toProcessId).1
  refine ⟨next,?_,removed.2,removed.1.noNotification,pipes,?_⟩
  · rcases shape with rfl | rfl <;> exact ret.idle
  have same : k = (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.removedLeader) ctx.kernel tid task.process := by
    simp only [leader,k,VM.retireExitTask,show tid.toProcessId.leaderTid = tid from rfl,beq_self_eq_true,ite_true]
    rfl
  have noChildren := ret.noChildren facts off
  have noMembers := ret.noMembers facts.leaders
  rw [← leader,same] at present finish noMembers
  rw [same] at noChildren
  have body := notify_stage_of_last_leader (ctx := ctx) selected
    (by simpa only [KernelData.currentTask?,selected,Option.bind_some] using found)
    stage (by rw [leader]; rfl) (leader ▸ other) noChildren noMembers present finish
  rw [← status,← leader]
  simpa only [Exit.advance,stage] using body

/-- Copy of `JointStages.finish` with the release of `child_release_sink`: given an outside reader
of `sink` and private, socket-free descriptors, the four stages publish exactly the caller's exit,
queue no notification and keep the sink row, or stop at a model gap. -/
theorem jointStagesExact {k : KernelData} {tid task child sink}
    (active : ExitGroupCall.Active child {k with current := none})
    (tables : ReleaseTables k) (off : tid ≠ pid1) (row : k.task? tid = some task) (robust : task.robustHead = 0)
    (status : ExitStatus) (phase : task.phase = .exiting ⟨status,.cleanup,none,none,false⟩)
    (answers : List Answer) (cpu : CpuInfo) {table reader f}
    (tab : k.fileTable? task.fileTable = some table)
    (opened : k.openFiles.openFiles.get? reader = some f) (pipe : f.target = .pipe sink)
    (separate : ∀ p ∈ table.descriptors.toList, p.2.openFileId ≠ reader)
    (plain : ∀ p ∈ table.descriptors.toList, ∀ o, k.openFiles.openFiles.get? p.2.openFileId = some o →
      ∀ sid, o.target ≠ .socket sid)
    (peer : ∃ id r, id ≠ tid ∧ k.task? id = some r ∧ r.holdsResources = true)
    (privateTable : ∀ id r, id ≠ tid → k.task? id = some r → r.holdsResources = true →
      r.fileTable ≠ task.fileTable) :
    (∃ next, next.current = none ∧ next.task? tid = none ∧ next.notifyingChild = none ∧
      next.pipe? sink = k.pipe? sink ∧
      (Exit.runStages tid (clear := some false)).run ⟨k,answers,[],some [],cpu⟩ =
        .ok ((),⟨next,answers,[.exit tid.toProcessId (((k.process? task.process).bind (·.groupExit)).getD status)],
          some [],cpu⟩)) ∨
    ∃ why, (Exit.runStages tid (clear := some false)).run ⟨k,answers,[],some [],cpu⟩ = .error (.gap why) := by
  let w₀ : Task.ExitWork := ⟨status,.cleanup,none,none,false⟩
  let w₁ : Task.ExitWork := {w₀ with status := ((k.process? task.process).bind (·.groupExit)).getD status, pfExiting := true}
  let w₂ : Task.ExitWork := {w₁ with stage := .release}
  let w₃ : Task.ExitWork := {w₂ with stage := .notify}
  let k₁ := parkAt k tid w₁
  let k₂ := parkAt k₁ tid w₂
  let t₁ := stageTask task w₁
  let t₂ := stageTask t₁ w₂
  have row₁ : k₁.task? tid = some t₁ := parkRow row w₁
  have row₂ : k₂.task? tid = some t₂ := parkRow row₁ w₂
  have current {g : KernelData} {t} (hit : g.task? tid = some t) : (selectAt g tid).currentTask? = some t := by
    exact hit
  have a₀ : (Exit.advance w₀ (some false)).run ⟨selectAt k tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₁,answers,[],some [],cpu⟩) := by
    simp [Exit.advance,getCurrentTask,current (g := k) row,getCurrent,show (selectAt k tid).current = some tid from rfl,
      w₀,w₁,k₁,parkAt,stageTask,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
    repeat' apply And.intro
    all_goals rfl
  have a₁ : (Exit.advance w₁ (some false)).run ⟨selectAt k₁ tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₂,answers,[],some [],cpu⟩) := by
    have zero : t₁.robustHead = 0 := robust
    simp [Exit.advance,getCurrentTask,current (g := k₁) row₁,getCurrent,show (selectAt k₁ tid).current = some tid from rfl,
      w₁,w₀,Exit.cleanup,Exit.robustCleanup,zero,k₂,w₂,parkAt,stageTask,modifyKernel,setKernel,bind,
      StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
    repeat' apply And.intro
    all_goals rfl
  let base := VM.finishExitStage (selectAt k₂ tid) tid w₂ .notify
  have baseTables : ReleaseTables base := tables.frame rfl rfl rfl rfl
  let t₃ := stageTask t₂ w₃
  have baseRow : base.task? tid = some t₃ := parkRow row₂ w₃
  have others (id : Tid) (ne : id ≠ tid) : base.task? id = k.task? id := by
    rw [finishExitStage_task,if_neg (Ne.symm ne)]
    exact (parkOther (k := k₁) w₂ ne).trans (parkOther (k := k) w₁ ne)
  have idle : t₃.holdsResources = false := by simp [t₃,stageTask,w₃,Task.holdsResources,Task.exitWork]
  have files : ChildReleaseFiles base t₂ table reader f sink := by
    obtain ⟨pid',root,ne',atRoot,rootHolds⟩ := peer
    refine ⟨⟨baseTables.noKvm.files,baseTables.noKvm.vms⟩,opened,pipe,?_,?_,rfl,tab,separate,plain⟩
    · have member : (pid',root) ∈ base.tasks.toList :=
        Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ((others pid' ne').trans atRoot)
      have holds : (pid',root) ∈ base.tasks.toList.filter (·.2.holdsResources) :=
        List.mem_filter.mpr ⟨member,rootHolds⟩
      cases xs : base.tasks.toList.filter (·.2.holdsResources) with
      | nil => rw [xs] at holds; contradiction
      | cons => rfl
    · apply List.any_eq_false.mpr
      rintro ⟨id,r⟩ present eq
      obtain ⟨inList,keeps⟩ := List.mem_filter.mp present
      have atR : base.task? id = some r := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inList
      by_cases same : id = tid
      · subst id
        rw [baseRow] at atR
        cases Option.some.inj atR
        exact absurd keeps (by simp [idle])
      · rw [others id same] at atR
        exact privateTable id r same atR keeps (beq_iff_eq.mp eq)
  have f₀ : (k.task? tid).bind Task.exitWork = some w₀ := by simp [row,Task.exitWork,phase,w₀]
  have f₁ : (k₁.task? tid).bind Task.exitWork = some w₁ := by rw [row₁]; rfl
  have f₂ : (k₂.task? tid).bind Task.exitWork = some w₂ := by rw [row₂]; rfl
  have frame := child_release_sink files
  cases released : base.releaseDepartedE [t₂] with
  | error stop =>
    rw [released] at frame
    obtain ⟨why,rfl⟩ := frame
    have err : base.releaseDeparted [t₂] = .error why := by
      unfold KernelData.releaseDepartedE at released
      split at released
      · cases released
      · rename_i reason found; cases released; exact found
    have a₂ : (Exit.advance w₂ (some false)).run ⟨selectAt k₂ tid,answers,[],some [],cpu⟩ = .error (.gap why) := by
      rw [VM.exit_release_run (selectAt k₂ tid) tid t₂ w₂ (some false) answers [] (some []) cpu rfl row₂ rfl,err]
      try rfl
    refine .inr ⟨why,?_⟩
    dsimp only [StateT.run,selectAt] at a₀ a₁ a₂
    simp [Exit.runStages,f₀,f₁,f₂,w₀,w₁,w₂,setKernel,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
      StateT.run,Except.bind,Except.pure,a₀,a₁,a₂]
  | ok pair =>
    obtain ⟨k₃,es⟩ := pair
    rw [released] at frame
    obtain ⟨rfl,pipeEq,_,_,tasksEq⟩ := frame
    have a₂ : (Exit.advance w₂ (some false)).run ⟨selectAt k₂ tid,answers,[],some [],cpu⟩ =
        .ok (.exits,⟨k₃,answers,[],some [],cpu⟩) := by
      obtain ⟨run,outs⟩ := KernelData.releaseDepartedE_ok released
      rw [VM.exit_release_run (selectAt k₂ tid) tid t₂ w₂ (some false) answers [] (some []) cpu rfl row₂ rfl,run]
      have same : KernelData.releaseOutputs (selectAt k₂ tid) k₃ = KernelData.releaseOutputs base k₃ :=
        KernelData.releaseOutputs_congr rfl
      simp only [setReleased_run,same,← outs,List.nil_append]
      try rfl
    have row₃ : k₃.task? tid = some t₃ := by
      change k₃.tasks.get? tid = _
      rw [tasksEq]
      exact baseRow
    have procs : k₃.processes = k.processes := (MaskSteps.releaseDeparted baseTables.protocols released).2
    have leader : task.process = tid.toProcessId := active.handler.facts.leaders tid task row
    have again (x : Option ExitStatus) (y : ExitStatus) : x.getD (x.getD y) = x.getD y := by cases x <;> rfl
    have code₃ : (((selectAt k₃ tid).process? tid.toProcessId).bind (·.groupExit)).getD w₃.status = w₃.status := by
      change ((k₃.processes.get? tid.toProcessId).bind (·.groupExit)).getD
        (((k.process? task.process).bind (·.groupExit)).getD status) = _
      rw [procs,← leader]
      exact again _ _
    have b₀ := selectedActive active row phase
    have b₁ := selectedActive (activeAfter b₀ off rfl row phase a₀ row₁) row₁ (show t₁.phase = .exiting w₁ from rfl)
    have b₂ := selectedActive (activeAfter b₁ off rfl row₁ rfl a₁ row₂) row₂ (show t₂.phase = .exiting w₂ from rfl)
    have b₃ := selectedActive (activeAfter b₂ off rfl row₂ rfl a₂ row₃) row₃ (show t₃.phase = .exiting w₃ from rfl)
    obtain ⟨next,idleNext,gone,quietNext,npipes,a₃⟩ :=
      notifyExact (ctx := ⟨selectAt k₃ tid,answers,[],some [],cpu⟩) (work := w₃) b₃ off rfl row₃ rfl code₃
    have f₃ : (k₃.task? tid).bind Task.exitWork = some w₃ := by rw [row₃]; rfl
    refine .inl ⟨next,idleNext,gone,quietNext,?_,?_⟩
    · have kept : next.pipes = k₃.pipes := npipes
      change next.pipes.get? sink = k.pipes.get? sink
      rw [kept]
      exact pipeEq
    · dsimp only [StateT.run,selectAt] at a₀ a₁ a₂ a₃
      simp [Exit.runStages,f₀,f₁,f₂,f₃,w₀,w₁,w₂,w₃,setKernel,modify,modifyGet,MonadStateOf.modifyGet,
        StateT.modifyGet,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
        StateT.run,Except.bind,Except.pure,a₀,a₁,a₂,a₃]

/-- The joint inline packet: given the release files of the engine's table, it publishes exactly
the caller's committed exit, retires the caller, queues no notification and keeps the sink row. -/
theorem jointInline {s : KernelState} {tid task entry u es child sink} (site : ExitCaller s.external tid task)
    (off : tid ≠ pid1) (active : ExitGroupCall.Active child s.external)
    (tables : ReleaseTables s.external) (robust : task.robustHead = 0)
    (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (filters : task.seccompFilters = []) (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (positive : 0 < tid.val)
    (spaces : ∀ id t, id ≠ tid → s.external.task? id = some t → t.space ≠ task.space)
    {table reader f} (tab : s.external.fileTable? task.fileTable = some table)
    (opened : s.external.openFiles.openFiles.get? reader = some f) (pipe : f.target = .pipe sink)
    (separate : ∀ p ∈ table.descriptors.toList, p.2.openFileId ≠ reader)
    (plain : ∀ p ∈ table.descriptors.toList, ∀ o, s.external.openFiles.openFiles.get? p.2.openFileId = some o →
      ∀ sid, o.target ≠ .socket sid)
    (peer : ∃ id r, id ≠ tid ∧ s.external.task? id = some r ∧ r.holdsResources = true)
    (privateTable : ∀ id r, id ≠ tid → s.external.task? id = some r → r.holdsResources = true →
      r.fileTable ≠ task.fileTable)
    (step : Engine.step P s (.reply [.value tid.val]) = .next u es) :
    es = [.exit tid.toProcessId
        (site.proc.groupExit.getD (.exited ((Engine.syscallArguments entry.context).arg1.setWidth 8).toNat))] ∧
      u.external.task? tid = none ∧ u.external.notifyingChild = none ∧
      u.external.pipe? sink = s.external.pipe? sink := by
  let raw := Engine.syscallArguments entry.context
  let status : ExitStatus := .exited (raw.arg1.setWidth 8).toNat
  let k' := ExitGroupPacket.committed s.external tid task site.proc status
  obtain ⟨r,ran,done_⟩ := groupReplyRuns site.current site.found phase filters number step
  let actual := site.proc.groupExit.getD status
  let work : Task.ExitWork := ⟨actual,.cleanup,none,none,false⟩
  let t := Rseq.clear {task with phase := .exiting work, pendingSignals := []}
  have rows (id : Tid) : k'.task? id = if tid = id then some t else s.external.task? id := by
    have eq := startGroupExit_task s.external tid task site.proc status entry site.found phase quiet id
    exact eq
  have row : k'.task? tid = some t := by rw [rows,if_pos rfl]
  have othersK (id : Tid) (ne : id ≠ tid) : k'.task? id = s.external.task? id := by
    rw [rows,if_neg (Ne.symm ne)]
  have frame := (KernelFrame.Stored.groupExit s.external task.process site.proc status [(tid,task)]).fields
  have ofiles : k'.openFiles = s.external.openFiles := by have e := congrArg KernelData.openFiles frame; exact e
  have ftabs : k'.fileTables = s.external.fileTables := by have e := congrArg KernelData.fileTables frame; exact e
  have kpipes : k'.pipes = s.external.pipes := by have e := congrArg KernelData.pipes frame; exact e
  have outside : k'.tasks.toList.any (fun (_, x) =>
      x.process != task.process && x.holdsResources && x.space == task.space) = false :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitGroupPacket
      ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupPacket.noOutsideHolder) site status entry phase quiet spaces
  have peer' : ∃ id r, id ≠ tid ∧ k'.task? id = some r ∧ r.holdsResources = true := by
    obtain ⟨id,r,ne,hit,holds⟩ := peer
    exact ⟨id,r,ne,(othersK id ne).trans hit,holds⟩
  have private' (id : Tid) (r : Task) (ne : id ≠ tid) (hit : k'.task? id = some r) (holds : r.holdsResources = true) :
      r.fileTable ≠ t.fileTable :=
    privateTable id r ne ((othersK id ne).symm.trans hit) holds
  have tab' : k'.fileTable? t.fileTable = some table := by
    change k'.fileTables.get? task.fileTable = _
    rw [ftabs]
    exact tab
  have opened' : k'.openFiles.openFiles.get? reader = some f := by rw [ofiles]; exact opened
  have plain' : ∀ p ∈ table.descriptors.toList, ∀ o, k'.openFiles.openFiles.get? p.2.openFileId = some o →
      ∀ sid, o.target ≠ .socket sid := by
    intro p mem o hit
    rw [ofiles] at hit
    exact plain p mem o hit
  have commits : (k'.process? task.process).bind (·.groupExit) = some actual :=
    startGroupExit_commits s.external site.group status [(tid,task)]
  rcases jointStagesExact (ExitGroupPacket.committedActive site status off active)
      (ExitGroupPacket.committedTables site status quiet tables) off row (show t.robustHead = 0 from robust)
      actual rfl [] (Engine.cpuInfo P) tab' opened' pipe separate plain' peer' private' with
    ⟨next,_,gone,clear,pipes,stages⟩ | ⟨why,gap⟩
  · rw [executeOk site raw (Engine.cpuInfo P) entry phase positive outside stages] at ran
    cases ran
    obtain ⟨atU,rfl,_⟩ := completeSyscall_exits rfl done_
    refine ⟨?_,atU ▸ gone,atU ▸ clear,?_⟩
    · change [Event.exit tid.toProcessId (((k'.process? task.process).bind (·.groupExit)).getD actual)] = _
      rw [commits]
      rfl
    · rw [atU,pipes]
      change k'.pipes.get? sink = s.external.pipes.get? sink
      rw [kpipes]
  · rw [executeGap site raw (Engine.cpuInfo P) entry phase positive outside gap] at ran
    cases ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupInline
