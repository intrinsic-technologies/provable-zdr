import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustReplies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloExitReady
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.EngineRun
import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies
import ProvableZdr.Gate.Proof.Machine.Fields.Sockets
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1
import ProvableZdr.Gate.Proof.Machine.Fields.DefaultActions
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitRows
import ProvableZdr.Gate.TraceProofs.ChildReplySite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTrapFiles
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseStep
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles
import ProvableZdr.Gate.Proof.Machine.Extra.ExitNotify

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupPacket
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

structure ExitCaller (k : KernelData) (tid : Tid) (task : Task) where
  proc : LinuxUser.Process
  current : k.current = some tid
  found : k.task? tid = some task
  group : k.process? task.process = some proc
  members : k.threadsInOrder task.process = [(tid,task)]
  init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()

private def unusableHead : List Answer → Bool
  | .yield :: _ | .value _ :: _ => false
  | _ => true

private def headError : List Answer → ReplyError
  | [] => .missing
  | _ => .invalid

private theorem rejectedHead {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (answers : List Answer) (cpu : CpuInfo) (invalid : unusableHead answers = true) :
    (Exit.group status).run ⟨k,answers,[],some [],cpu⟩ = .error (.input (headError answers)) := by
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
  cases answers with
  | nil => simp [-BitVec.toNat_setWidth,headError,setKernel,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,Exit.YieldChoice.read,Exit.LastHolderChoice.read,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,pure,StateT.pure,Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,StateT.lift]
  | cons a rest =>
    cases a <;> first | contradiction | simp [-BitVec.toNat_setWidth,headError,setKernel,set,StateT.set,MonadStateOf.set,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,Exit.YieldChoice.read,Exit.LastHolderChoice.read,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,pure,StateT.pure,Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,StateT.lift]

/-- A leading yield commits the group and consumes just that answer before returning. -/
private theorem yieldHead {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (rest : List Answer) (cpu : CpuInfo) :
    (Exit.group status).run ⟨k,.yield :: rest,[],some [],cpu⟩ =
      .ok (.exits,⟨startGroupExit k tid task site.proc (.exited (status.setWidth 8).toNat),rest,[],some [],cpu⟩) := by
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
  simp [startGroupExit,startGroupExitMembers,Exit.YieldChoice.read,Exit.LastHolderChoice.read,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,readAnswer,modifyKernel,setKernel,
    bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,
    set,StateT.set,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]

private theorem noOutsideHolder {k tid task} (site : ExitCaller k tid task) (status : ExitStatus)
    (entry : SyscallEntry) (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (separate : ∀ other t, other ≠ tid → k.task? other = some t → t.space ≠ task.space) :
    (startGroupExit k tid task site.proc status).tasks.toList.any (fun (_, t) =>
      t.process != task.process && t.holdsResources && t.space == task.space) = false := by
  apply List.any_eq_false.mpr
  rintro ⟨id,t⟩ mem
  have found : (startGroupExit k tid task site.proc status).task? id = some t :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  rw [startGroupExit_task k tid task site.proc status entry site.found phase quiet] at found
  by_cases eq : tid = id
  · rw [ite_eq_left eq] at found
    cases Option.some.inj found
    simp [Rseq.clear]
  · rw [ite_eq_right eq] at found
    simp [separate id t (Ne.symm eq) found]

private theorem wrongLast {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (last : Nat) (rest : List Answer) (cpu : CpuInfo) (different : last ≠ tid.val)
    (entry : SyscallEntry) (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (separate : ∀ other t, other ≠ tid → k.task? other = some t → t.space ≠ task.space) :
    (Exit.group status).run ⟨k,.value last :: rest,[],some [],cpu⟩ = .error (.input .invalid) := by
  have holds : task.holdsResources = true := by simp [Task.holdsResources,Task.exitWork,phase]
  have other : (tid.val == last) = false := by simpa using Ne.symm different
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
    Exit.YieldChoice.read,Exit.LastHolderChoice.read,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,readAnswer,set,StateT.set,MonadStateOf.set,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,holds,other]
  generalize hF : Exit.beginThread _ tid task _ false = F
  have noExternal : F.tasks.toList.any (fun (_, t) =>
      t.process != task.process && t.holdsResources && t.space == task.space) = false := by
    rw [← hF]
    exact noOutsideHolder site (.exited (status.setWidth 8).toNat) entry phase quiet separate
  by_cases zero : last = 0 <;> simp [zero,noExternal,holds,Ne.symm different,StateT.lift,StateT.bind,bind,Except.bind]

theorem yieldResult {k tid task} (site : ExitCaller k tid task) (raw : RawArguments)
    (rest : List Answer) (cpu : CpuInfo) :
    let status := raw.arg1.setWidth 32
    let u := startGroupExit k tid task site.proc (.exited (status.setWidth 8).toNat)
    Syscalls.execute k ExitGroup.number raw (.yield :: rest) cpu =
      if rest = [] then .ok ⟨.exits,u,[]⟩ else .error (.input .extra) := by
  let body := ExitGroup.execute (raw.arg1.setWidth 32)
  have ran := withDriverReleaseOnReturn_run_exits (growingStacks body) _ _
    (growingStacks_run_ok body ⟨k,.yield :: rest,[],none,cpu⟩ _ _ (yieldHead site _ rest cpu))
  change runOutcome k _ (withDriverReleaseOnReturn (growingStacks body)) cpu = _
  simp only [runOutcome,StateT.run] at ran ⊢
  rw [ran]
  cases rest <;> rfl

def committed (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) : KernelData :=
  let actual := proc.groupExit.getD status
  let filtered := {k with pendingExecs := k.pendingExecs.filter (fun id _ => !(k.task? id).any (fun (t : Task) => t.process == task.process))}
  Exit.beginThread (filtered.modifyProcess task.process fun p => {p with groupExit := some actual}) tid task actual false

theorem committedTables {k tid task} (site : ExitCaller k tid task) (status : ExitStatus)
    (quiet : task.signalPending = false) (tables : Extra.KernelStop.ReleaseTables k) :
    Extra.KernelStop.ReleaseTables (committed k tid task site.proc status) := by
  have noWake (g : KernelData) : g.retargetSignals tid task (~~~task.blockedSignals) = g := by
    simp [KernelData.retargetSignals,quiet]
  unfold committed Exit.beginThread
  simp only [Id.run]
  split
  · exact tables.frame rfl rfl rfl rfl
  · simp only [noWake]
    repeat' first | exact tables.frame rfl rfl rfl rfl | split

theorem committedActive {k tid task child} (site : ExitCaller k tid task) (status : ExitStatus)
    (off : tid ≠ pid1) (active : Procs.ExitGroupCall.Active child k) :
    Procs.ExitGroupCall.Active child {committed k tid task site.proc status with current := none} := by
  let ctx : Context := ⟨k,[],[],none,{}⟩
  apply Procs.ExitGroupCall.commit (ctx := ctx) (last := {ctx with kernel := committed k tid task site.proc status})
    (status := status) (ids := [(tid,task)]) active site.found off
  rw [Files.commit_group_eq]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,ctx,site.group,site.members]
  rfl

private theorem valueHeadMap {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (rest : List Answer) (cpu : CpuInfo) (entry : SyscallEntry) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (positive : 0 < tid.val)
    (separate : ∀ other t, other ≠ tid → k.task? other = some t → t.space ≠ task.space)
    (result : Except Stop (Unit × Context)) (stages : (Exit.runStages tid (clear := some false)).run
      ⟨committed k tid task site.proc (.exited (status.setWidth 8).toNat),rest,[],some [],cpu⟩ = result) :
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
    Exit.YieldChoice.read,Exit.LastHolderChoice.read,readIfNext,peekAnswer?,discard,Functor.mapConst,StateT.map,Function.comp_apply,Function.const_apply,readAnswer,set,StateT.set,MonadStateOf.set,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,nz,holds]
  generalize hF : Exit.beginThread _ tid task _ false = F
  have noExternal : F.tasks.toList.any (fun (_, t) =>
      t.process != task.process && t.holdsResources && t.space == task.space) = false := by
    rw [← hF]
    exact noOutsideHolder site (.exited (status.setWidth 8).toNat) entry phase quiet separate
  -- lean-x86: the holder's admission is a `dite` inside `LastHolderChoice.read`.
  rw [dif_pos (by simp [noExternal,holds,Nat.pos_iff_ne_zero.mp positive])]
  simp only [StateT.bind,StateT.pure,pure,Except.pure,bne_self_eq_false]
  change committed k tid task site.proc (.exited (status.setWidth 8).toNat) = F at hF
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

private theorem valueHead {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (rest : List Answer) (cpu : CpuInfo) (entry : SyscallEntry) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (positive : 0 < tid.val)
    (separate : ∀ other t, other ≠ tid → k.task? other = some t → t.space ≠ task.space)
    {next events} (stages : (Exit.runStages tid (clear := some false)).run
      ⟨committed k tid task site.proc (.exited (status.setWidth 8).toNat),rest,[],some [],cpu⟩ =
      .ok ((),⟨next,rest,events,some [],cpu⟩)) :
    (Exit.group status).run ⟨k,.value tid.val :: rest,[],some [],cpu⟩ =
      .ok (.exits,⟨next,rest,events,some [],cpu⟩) := by
  exact valueHeadMap site status rest cpu entry phase quiet positive separate _ stages

/-- A successful uninterrupted exit runs the four stages. Any answers they leave
are checked by the outer syscall decoder. -/
theorem valueResult {k tid task} (site : ExitCaller k tid task) (raw : RawArguments)
    (rest : List Answer) (cpu : CpuInfo) (entry : SyscallEntry) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (positive : 0 < tid.val)
    (separate : ∀ id t, id ≠ tid → k.task? id = some t → t.space ≠ task.space)
    {next events} (stages : (Exit.runStages tid (clear := some false)).run
      ⟨committed k tid task site.proc (.exited (raw.arg1.setWidth 8).toNat),rest,[],some [],cpu⟩ =
      .ok ((),⟨next,rest,events,some [],cpu⟩)) :
    Syscalls.execute k ExitGroup.number raw (.value tid.val :: rest) cpu =
      if rest = [] then .ok ⟨.exits,next,events⟩ else .error (.input .extra) := by
  let body := ExitGroup.execute (raw.arg1.setWidth 32)
  have stage := valueHead site (raw.arg1.setWidth 32) rest cpu entry phase quiet positive separate (by simpa using stages)
  have ran := withDriverReleaseOnReturn_run_exits (growingStacks body) _ _
    (growingStacks_run_ok body ⟨k,.value tid.val :: rest,[],none,cpu⟩ _ _ stage)
  change runOutcome k _ (withDriverReleaseOnReturn (growingStacks body)) cpu = _
  simp only [runOutcome,StateT.run] at ran ⊢
  rw [ran]
  cases rest <;> rfl

theorem acceptedPacket {k tid task raw answers cpu r} (site : ExitCaller k tid task)
    {entry : SyscallEntry} (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (positive : 0 < tid.val) (separate : ∀ id t, id ≠ tid → k.task? id = some t → t.space ≠ task.space)
    (stages : ∀ rest, ∃ next events, (Exit.runStages tid (clear := some false)).run
      ⟨committed k tid task site.proc (.exited (raw.arg1.setWidth 8).toNat),rest,[],some [],cpu⟩ =
      .ok ((),⟨next,rest,events,some [],cpu⟩))
    (ran : Syscalls.execute k ExitGroup.number raw answers cpu = .ok r) :
    answers = [.yield] ∨ answers = [.value tid.val] := by
  by_cases invalid : unusableHead answers = true
  · have err : Syscalls.execute k ExitGroup.number raw answers cpu = .error (.input (headError answers)) := by
      apply runOutcome_release_error _ _ (growingStacks (ExitGroup.execute _))
      apply growingStacks_run_error _ ⟨k,answers,[],none,cpu⟩ _ (rejectedHead site _ _ _ invalid)
      cases answers <;> exact fun _ _ _ _ => nofun
    rw [err] at ran; contradiction
  obtain ⟨rest,rfl⟩ | ⟨last,rest,rfl⟩ : (∃ rest, answers = .yield :: rest) ∨
      ∃ last rest, answers = .value last :: rest := by
    cases answers with
    | nil => exact (invalid rfl).elim
    | cons a rest => cases a <;> first | exact (invalid rfl).elim | exact .inl ⟨_,rfl⟩ | exact .inr ⟨_,_,rfl⟩
  · rw [yieldResult site] at ran; split at ran <;> simp_all
  · by_cases same : last = tid.val
    · subst last
      obtain ⟨v,ev,ok⟩ := stages rest
      rw [valueResult site raw rest cpu entry phase quiet positive separate ok] at ran
      split at ran <;> simp_all
    · have err : Syscalls.execute k ExitGroup.number raw (.value last :: rest) cpu = .error (.input .invalid) := by
        apply runOutcome_release_error _ _ (growingStacks (ExitGroup.execute _))
        exact growingStacks_run_error _ ⟨k,_,[],none,cpu⟩ _ (wrongLast site _ _ _ _ same entry phase quiet separate)
          (fun _ _ _ _ => nofun)
      rw [err] at ran; contradiction

namespace JointStages
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Procs

/-- The final stage publishes the child and removes the selected task. Release
events already in the context precede the exit event in either publication case. -/
theorem notify {ctx : Context} {tid task work child} (active : ExitGroupCall.Active child ctx.kernel)
    (off : tid ≠ pid1) (selected : ctx.kernel.current = some tid) (found : ctx.kernel.task? tid = some task)
    (stage : work.stage = .notify) :
    ∃ next events, next.current = none ∧ next.task? tid = none ∧
      (Exit.advance work (some false)).run ctx =
        .ok (.exits,{ctx with kernel := next, events := ctx.events ++ events}) := by
  have facts := active.handler.facts
  have leader := facts.leaders tid task found
  obtain ⟨_,group⟩ := row_process facts.tasks found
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
  obtain ⟨next,finish,shape⟩ := finish_child_cases
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitNotify ProvableZdr.Gate.Proof.Procs.Retirement.parents) ret facts.parents)
    init quiet (fun p hit => active.handler.ready.actions .namespaceInit p (atGroup.symm.trans hit) _)
    other present (proc.groupExit.getD work.status) work.status
  refine ⟨next,[.exit tid.toProcessId (proc.groupExit.getD work.status)],?_,?_,?_⟩
  · rcases shape with rfl | rfl <;> exact ret.idle
  · exact (ret.finish_removed facts active.init active.quiet active.handler.ready.actions off active.handler.empty finish).2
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
  rw [← leader]
  simpa only [Exit.advance,stage] using body

open Extra.KernelStop

private def select (k : KernelData) (tid : Tid) := {k with current := some tid}

private def phaseTask (task : Task) (w : Task.ExitWork) : Task := {task with phase := .exiting w}

private def park (k : KernelData) (tid : Tid) (w : Task.ExitWork) : KernelData :=
  {k.modifyTask tid (phaseTask · w) with current := none}

private theorem parkRow {k tid task} (row : k.task? tid = some task) (w : Task.ExitWork) :
    (park k tid w).task? tid = some (phaseTask task w) := by
  change (k.modifyTask tid _).task? tid = _
  simp [Procs.task?_modifyTask,row]

private theorem selectedActive {k tid task work child} (active : ExitGroupCall.Active child {k with current := none})
    (row : k.task? tid = some task) (phase : task.phase = .exiting work) :
    ExitGroupCall.Active child (select k tid) := by
  apply active.selection (some tid)
  exact active.handler.facts.select (t := tid) (target := task) row
    (fun _ _ eq => by rw [phase] at eq; cases eq) (fun eq => by rw [phase] at eq; cases eq) (by rw [phase]; rfl)

private theorem activeAfter {c final : Context} {tid task work out child clear nextTask}
    (active : ExitGroupCall.Active child c.kernel) (off : tid ≠ pid1) (selected : c.kernel.current = some tid)
    (row : c.kernel.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run c = .ok (out,final)) (present : final.kernel.task? tid = some nextTask) :
    ExitGroupCall.Active child {final.kernel with current := none} := by
  cases active.stage selected row phase off ran with
  | active h => exact h
  | removed _ gone => exact (Option.some_ne_none _ (present.symm.trans gone)).elim

/-- A queued engine that never held a wait completes all four stages in the
caller-selected packet. Each stage leaves the remaining answers untouched. -/
theorem finish {k : KernelData} {tid task child} (active : ExitGroupCall.Active child {k with current := none})
    (tables : ReleaseTables k) (off : tid ≠ pid1) (row : k.task? tid = some task) (robust : task.robustHead = 0)
    (status : ExitStatus) (phase : task.phase = .exiting ⟨status,.cleanup,none,none,false⟩)
    (answers : List Answer) (cpu : CpuInfo) :
    ∃ next events, next.current = none ∧ next.task? tid = none ∧
      (Exit.runStages tid (clear := some false)).run ⟨k,answers,[],some [],cpu⟩ =
        .ok ((),⟨next,answers,events,some [],cpu⟩) := by
  let w₀ : Task.ExitWork := ⟨status,.cleanup,none,none,false⟩
  let w₁ : Task.ExitWork := {w₀ with status := ((k.process? task.process).bind (·.groupExit)).getD status, pfExiting := true}
  let w₂ : Task.ExitWork := {w₁ with stage := .release}
  let w₃ : Task.ExitWork := {w₂ with stage := .notify}
  let k₁ := park k tid w₁
  let k₂ := park k₁ tid w₂
  let t₁ := phaseTask task w₁
  let t₂ := phaseTask t₁ w₂
  have row₁ : k₁.task? tid = some t₁ := parkRow row w₁
  have row₂ : k₂.task? tid = some t₂ := parkRow row₁ w₂
  have current {g : KernelData} {t} (hit : g.task? tid = some t) : (select g tid).currentTask? = some t := by
    exact hit
  have a₀ : (Exit.advance w₀ (some false)).run ⟨select k tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₁,answers,[],some [],cpu⟩) := by
    simp [Exit.advance,getCurrentTask,current (g := k) row,getCurrent,show (select k tid).current = some tid from rfl,
      w₀,w₁,k₁,park,phaseTask,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
    repeat' apply And.intro
    all_goals rfl
  have a₁ : (Exit.advance w₁ (some false)).run ⟨select k₁ tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₂,answers,[],some [],cpu⟩) := by
    have zero : t₁.robustHead = 0 := robust
    simp [Exit.advance,getCurrentTask,current (g := k₁) row₁,getCurrent,show (select k₁ tid).current = some tid from rfl,
      w₁,w₀,Exit.cleanup,Exit.robustCleanup,zero,k₂,w₂,park,phaseTask,modifyKernel,setKernel,bind,
      StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
    repeat' apply And.intro
    all_goals rfl
  let base := VM.finishExitStage (select k₂ tid) tid w₂ .notify
  have baseTables : ReleaseTables base := tables.frame rfl rfl rfl rfl
  obtain ⟨k₃,es,released⟩ := departed_progress baseTables
  obtain ⟨plain,events⟩ := KernelData.releaseDepartedE_ok released
  have a₂ : (Exit.advance w₂ (some false)).run ⟨select k₂ tid,answers,[],some [],cpu⟩ =
      .ok (.exits,⟨k₃,answers,es,some [],cpu⟩) := by
    rw [VM.exit_release_run (select k₂ tid) tid t₂ w₂ (some false) answers [] (some []) cpu rfl row₂ rfl,plain,
      events,KernelData.releaseOutputs_congr (before' := base) (before := select k₂ tid) rfl]
    rfl
  let t₃ := phaseTask t₂ w₃
  have row₃ : k₃.task? tid = some t₃ := by
    have kept := (release_departed_files baseTables released).tasks
    have hit : base.task? tid = some t₃ := parkRow row₂ w₃
    simpa only [KernelData.task?,kept] using hit
  have b₀ := selectedActive active row phase
  have b₁ := selectedActive (activeAfter b₀ off rfl row phase a₀ row₁) row₁ (show t₁.phase = .exiting w₁ from rfl)
  have b₂ := selectedActive (activeAfter b₁ off rfl row₁ rfl a₁ row₂) row₂ (show t₂.phase = .exiting w₂ from rfl)
  have b₃ := selectedActive (activeAfter b₂ off rfl row₂ rfl a₂ row₃) row₃ (show t₃.phase = .exiting w₃ from rfl)
  obtain ⟨next,ev,idle,gone,a₃⟩ := notify (ctx := ⟨select k₃ tid,answers,es,some [],cpu⟩) (work := w₃) b₃ off rfl row₃ rfl
  refine ⟨next,es ++ ev,idle,gone,?_⟩
  dsimp only [StateT.run,select] at a₀ a₁ a₂ a₃
  have f₀ : (k.task? tid).bind Task.exitWork = some w₀ := by simp [row,Task.exitWork,phase,w₀]
  have f₁ : (k₁.task? tid).bind Task.exitWork = some w₁ := by rw [row₁]; rfl
  have f₂ : (k₂.task? tid).bind Task.exitWork = some w₂ := by rw [row₂]; rfl
  have f₃ : (k₃.task? tid).bind Task.exitWork = some w₃ := by rw [row₃]; rfl
  simp [Exit.runStages,f₀,f₁,f₂,f₃,w₀,w₁,w₂,w₃,setKernel,modify,modifyGet,MonadStateOf.modifyGet,
    StateT.modifyGet,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,
    StateT.run,Except.bind,Except.pure,a₀,a₁,a₂,a₃]


end JointStages

theorem acceptedJointPacket {k tid task raw answers cpu r child} (site : ExitCaller k tid task)
    (off : tid ≠ pid1) (active : Procs.ExitGroupCall.Active child k)
    (tables : Extra.KernelStop.ReleaseTables k) (robust : task.robustHead = 0)
    {entry : SyscallEntry} (phase : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (positive : 0 < tid.val) (separate : ∀ id t, id ≠ tid → k.task? id = some t → t.space ≠ task.space)
    (ran : Syscalls.execute k ExitGroup.number raw answers cpu = .ok r) :
    answers = [.yield] ∨ answers = [.value tid.val] := by
  apply acceptedPacket site phase quiet positive separate _ ran
  intro rest
  let status := ExitStatus.exited (raw.arg1.setWidth 8).toNat
  let actual := site.proc.groupExit.getD status
  let work : Task.ExitWork := ⟨actual,.cleanup,none,none,false⟩
  let t := Rseq.clear {task with phase := .exiting work, pendingSignals := []}
  have eq := startGroupExit_task k tid task site.proc status entry site.found phase quiet tid
  have row : (committed k tid task site.proc status).task? tid = some t := by
    change (committed k tid task site.proc status).task? tid = (if tid = tid then some t else k.task? tid) at eq
    simpa only [ite_true] using eq
  obtain ⟨next,ev,_,_,done_⟩ := JointStages.finish (committedActive site status off active)
    (committedTables site status quiet tables) off row (show t.robustHead = 0 from robust) actual rfl rest cpu
  exact ⟨next,ev,done_⟩

open ProvableZdr.Gate.FrameProofs

private theorem soloNotify (k : KernelData) (t : Tid) (task : Task) (proc : LinuxUser.Process)
    (work : Task.ExitWork) (cpu : CpuInfo) (current : k.current = some t) (found : k.task? t = some task)
    (alone : k.tasks.toList = [(t,task)]) (phase : task.phase = .exiting work) (stage : work.stage = .notify)
    (group : k.process? task.process = some proc) (committed : proc.groupExit = some work.status)
    (ordinary : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ())
    (children : task.process = .namespaceInit → t = k.namespaceReaper → ∀ pid child,
      k.process? pid = some child → pid ≠ task.process → child.exitStatus.isSome = true ∧ child.parentThread = some t) :
    ((lastExitParent task.process t k.namespaceReaper proc.parentThread).isSome = true → (Exit.advance work (some false)).run ⟨k,[],[],some [],cpu⟩ =
      .error (.gap "missing parent thread of an exiting process")) ∧
    (lastExitParent task.process t k.namespaceReaper proc.parentThread = none →
    ∃ dst : KernelData, (Exit.advance work (some false)).run ⟨k,[],[],some [],cpu⟩ =
        .ok (.exits,⟨dst,[],[.exit task.process work.status],some [],cpu⟩) ∧ dst.tasks.isEmpty = true) := by
  let retired := retireExitTask k t task.process
  let ctx : Context := ⟨k,[],[],some [],cpu⟩
  obtain ⟨ns,reaper⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_namespace) k t task.process
  have kept := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire) k t task.process
  obtain ⟨update,frame,lookup⟩ := kept task.process
  let p := update proc
  have entry : retired.process? task.process = some p := by rw [lookup,group]; rfl
  obtain ⟨pp,_,pg,_⟩ := frame proc
  have noGlobal : task.process.requireNotGlobalInit retired.hostFacts.nestedPidNamespace = .ok () := ns ▸ ordinary
  obtain ⟨adopted,q,reparent,empty,foundP,ns',qg,qp⟩ := reparent_last_ordinary retired t task p ctx
    ((privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty) k t task found alone) entry noGlobal (by
      intro init leader pid q fq ne
      obtain ⟨old,fo,hp,_,hg,hl⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.lookup) kept _ _ fq
      obtain ⟨zombie,owner⟩ := children init (leader.trans reaper) _ _ fo ne
      exact ⟨by simpa only [Process.exitStatus,hg,hl] using zombie,hp.trans owner⟩)
  have gone : adopted.tasks.toList = [] := List.isEmpty_iff.mp ((Std.TreeMap.isEmpty_toList).trans empty)
  have advance := runExitNotify_last k adopted t task q work [] (some []) cpu (some false) current found phase
    stage reparent gone foundP (ns' ▸ noGlobal)
  have status : q.groupExit.getD work.status = work.status := by rw [show q.groupExit = some work.status from qg.trans (pg.trans committed)]; rfl
  simp only [status,ite_self] at advance
  rw [finishProcess_last adopted _ q _ _ foundP empty] at advance
  have parent : q.parentThread = lastExitParent task.process t k.namespaceReaper proc.parentThread := by
    simpa only [show p.parentThread = proc.parentThread from pp, show retired.namespaceReaper = k.namespaceReaper from reaper] using qp
  constructor
  · intro missing
    simpa only [parent,missing,↓reduceIte] using advance
  · intro noParent
    simp only [show q.parentThread = none from parent.trans noParent,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at advance
    refine ⟨_,advance,?_⟩
    split <;> exact empty

private theorem soloBeforeNotify {k : KernelData} {t task proc status}
    (cpu : CpuInfo) (located : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (files : TerminalFilesQuiet k task.fileTable)
    (phase : task.phase = .exiting (stagedWork proc status .enter)) (robust : task.robustHead = 0)
    (group : ((k.process? task.process).bind (·.groupExit)).getD (proc.groupExit.getD status) =
      proc.groupExit.getD status) :
    ∃ dst fin, dst.current = some t ∧ dst.task? t = some fin ∧ dst.tasks.toList = [(t,fin)] ∧
      fin.phase = .exiting (stagedWork proc status (.stage .notify)) ∧ fin.process = task.process ∧
      dst.processes = k.processes ∧ dst.pipes = k.pipes ∧
      (Exit.runStages t (clear := some false)).run ⟨k,[],[],some [],cpu⟩ =
        ((Exit.advance (stagedWork proc status (.stage .notify)) (some false)).run ⟨dst,[],[],some [],cpu⟩).map
          (fun result => ((),result.2)) := by
  let work := stagedWork proc status
  let enter := enterExit {k with current := some t} t (work .enter)
  let clean := finishExitStage {enter with current := some t} t (work (.stage .cleanup)) .release
  let release := finishExitStage {clean with current := some t} t (work (.stage .release)) .notify
  let updated := fun stage => {task with phase := .exiting (work (.stage stage))}
  have first : enter.task? t = some (updated .cleanup) := by
    change (({k with current := some t} : KernelData).modifyTask t _).task? t = _
    rw [task?_modifyTask,ite_eq_left rfl]; change (k.task? t).map _ = _; rw [located]; rfl
  have batch := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.aloneModify)
  have list₁ : enter.tasks.toList = [(t,updated .cleanup)] := batch _ t task _ located alone
  have second : clean.task? t = some (updated .release) := by
    rw [finishExitStage_task,ite_eq_left rfl]; change (enter.task? t).map _ = _; rw [first]; rfl
  have list₂ : clean.tasks.toList = [(t,updated .release)] := batch _ t (updated .cleanup) _ first list₁
  have third : release.task? t = some (updated .notify) := by
    rw [finishExitStage_task,ite_eq_left rfl]; change (clean.task? t).map _ = _; rw [second]; rfl
  have list₃ : release.tasks.toList = [(t,updated .notify)] := batch _ t (updated .release) _ second list₂
  refine ⟨{release with current := some t},updated .notify,rfl,third,list₃,rfl,rfl,rfl,rfl,?_⟩
  apply runStages_notify t k enter clean release (some false) [] (some []) cpu (w₀ := work .enter)
    (w₁ := work (.stage .cleanup)) (w₂ := work (.stage .release)) (w₃ := work (.stage .notify))
  any_goals simp [located,phase,first,second,third,updated,work,Task.exitWork,stagedWork]
  · have hit : ({k with current := some t} : KernelData).currentTask? = some task := located
    have g : ((({k with current := some t} : KernelData).process? task.process).bind (·.groupExit)).getD (proc.groupExit.getD status) = proc.groupExit.getD status := group
    simp [Exit.advance,enter,enterExit,getCurrent,getCurrentTask,hit,work,stagedWork,g,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
  · have hit : ({enter with current := some t} : KernelData).currentTask? = some (updated .cleanup) := first
    have zero : (updated .cleanup).robustHead = 0 := robust
    simp [Exit.advance,getCurrent,getCurrentTask,hit,zero,clean,finishExitStage,work,stagedWork,Exit.cleanup,Exit.robustCleanup,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
  · have terminal : release.releaseDeparted [updated .release] = .ok release := by
      apply releaseDeparted_terminal
      simp [list₃,updated,Task.holdsResources,Task.exitWork,work,stagedWork]
    change (Exit.advance (work (.stage .release)) (some false)).run
      ⟨{clean with current := some t},[],[],some [],cpu⟩ = .ok (.exits,⟨release,[],[],some [],cpu⟩)
    rw [exit_release_run {clean with current := some t} t (updated .release) (work (.stage .release)) (some false) [] [] (some []) cpu rfl second rfl]
    rw [show (finishExitStage {clean with current := some t} t _ .notify).releaseDeparted _ = _
      from terminal]
    simp only [Syscalls.setReleased_run,Except.map,List.nil_append,
      KernelData.releaseOutputs_of_sockets (before := ({clean with current := some t} : KernelData))
        (after := release) rfl]


theorem soloStages {k tid task} (site : ExitCaller k tid task) (status : ExitStatus)
    (cpu : CpuInfo) (one : k.tasks.toList = [(tid,task)]) (source : FatalSource task.phase)
    (ordinary : task.process ≠ .namespaceInit) (robust : task.robustHead = 0)
    (files : TerminalFilesQuiet k task.fileTable) :
    let r := (Exit.runStages tid (clear := some false)).run
      ⟨committed k tid task site.proc status,[],[],some [],cpu⟩
    (∃ dst ev, r = .ok ((),⟨dst,[],ev,some [],cpu⟩)) ∨
      r = .error (.gap "missing parent thread of an exiting process") := by
  let k' := committed k tid task site.proc status
  let marked := {task with
    phase := .exiting (stagedWork site.proc status .enter),
    pendingSignals := [], rseq := none, rseqNotify := false}
  obtain ⟨found,alone,group⟩ := soloGroupStart site.found one source site.group status
  change k'.task? tid = some marked at found
  change k'.tasks.toList = [(tid,marked)] at alone
  change k'.process? task.process = _ at group
  have terminal : TerminalFilesQuiet k' marked.fileTable := trivial
  obtain ⟨dst,fin,cur,row,list,ph,pid,ps,_,stages⟩ := soloBeforeNotify cpu found alone terminal rfl robust (by
    change ((k'.process? task.process).bind _).getD _ = _
    rw [group]; rfl)
  have pg : dst.process? fin.process = some {site.proc with groupExit := some (site.proc.groupExit.getD status)} := by
    rw [pid]; change dst.processes.get? task.process = _
    rw [ps]; exact group
  have off : fin.process ≠ .namespaceInit := pid ▸ ordinary
  obtain ⟨bad,good⟩ := soloNotify dst tid fin _ _ cpu cur row list ph rfl pg rfl
    (by simp [ProcessId.requireNotGlobalInit,off]) (fun eq => (off eq).elim)
  cases e : lastExitParent fin.process tid dst.namespaceReaper site.proc.parentThread with
  | none =>
    obtain ⟨out,h,_⟩ := good e
    exact .inl ⟨out,_,stages.trans (by rw [h]; rfl)⟩
  | some parent => exact .inr (stages.trans (by rw [bad (by rw [e]; rfl)]; rfl))

theorem soloValue {k tid task} (site : ExitCaller k tid task) (raw : RawArguments)
    (cpu : CpuInfo) (entry : SyscallEntry) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (positive : 0 < tid.val)
    (one : k.tasks.toList = [(tid,task)]) (ordinary : task.process ≠ .namespaceInit)
    (robust : task.robustHead = 0) (files : TerminalFilesQuiet k task.fileTable) :
    (∃ dst ev, Syscalls.execute k ExitGroup.number raw [.value tid.val] cpu = .ok ⟨.exits,dst,ev⟩) ∨
    Syscalls.execute k ExitGroup.number raw [.value tid.val] cpu =
      .error (.gap "missing parent thread of an exiting process") := by
  have separate (id : Tid) (t : Task) (ne : id ≠ tid) (row : k.task? id = some t) : t.space ≠ task.space := by
    have listed := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row
    rw [one,List.mem_singleton] at listed
    exact (ne (congrArg Prod.fst listed)).elim
  rcases soloStages site (.exited (raw.arg1.setWidth 8).toNat) cpu one (.inr (.inr ⟨_,phase⟩)) ordinary robust files with ⟨dst,ev,ran⟩ | gap
  · exact .inl ⟨dst,ev,valueResult site raw [] cpu entry phase quiet positive separate ran⟩
  · apply Or.inr
    apply runOutcome_release_error
    apply growingStacks_run_error
    · apply valueHeadMap site (raw.arg1.setWidth 32) [] cpu entry phase quiet positive separate (.error _)
      simpa using gap
    · exact fun _ _ _ _ => nofun

theorem soloAccepted {loaded s tid ports history task entry} (site : ExitCaller s.external tid task)
    (pending : StartupCall.Pending s tid task entry)
    (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded history s)
    (live : ∀ edge ∈ history, Ladder.exitStatus? edge.events = none)
    (positive : 0 < tid.val) (one : s.external.tasks.toList = [(tid,task)])
    (ordinary : task.process ≠ .namespaceInit) (robust : task.robustHead = 0)
    (files : TerminalFilesQuiet s.external task.fileTable) {answers}
    (packet : answers = [.yield] ∨ answers = [.value tid.val]) :
    ∃ v ev, Engine.step P s (.reply answers) = .next v ev := by
  rcases packet with rfl | rfl
  · exact ⟨_,_,engine_reply_exitGroup_yield s tid task site.proc entry site.current site.found pending.phase
      pending.quiet pending.filters site.group one number site.init⟩
  have nogap := no_gap_after_prefix safe hist live (.reply [.value tid.val])
  obtain ⟨ref,hp,taskEq,entryEq⟩ := pendingSyscall?_of site.current site.found pending.phase
  rcases soloValue site (Engine.syscallArguments entry.context) (Engine.cpuInfo P) entry pending.phase
      pending.quiet positive one ordinary robust files with ⟨dst,ev,done_⟩ | gap
  · simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,hp,
      Engine.replySyscall,Engine.seccompVerdict,taskEq,pending.filters,entryEq,number,done_,
      Engine.completeSyscall,Rseq.guardTransition] at nogap ⊢
    split <;> rename_i h <;> simp only [h,ite_true,ite_false] at nogap
    · split <;> rename_i h2 <;> simp only [h2,ite_true,ite_false] at nogap
      · exact (nogap _ rfl).elim
      · exact ⟨_,_,rfl⟩
    · exact (nogap _ rfl).elim
  · exfalso
    apply nogap (.feature "missing parent thread of an exiting process")
    simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,hp,
      Engine.replySyscall,Engine.seccompVerdict,taskEq,pending.filters,entryEq,number,gap,Step.Result.ofStop]

theorem pairedAtSite {loaded j s tid ports history jt st entry answers u es child}
    (joint : ExitCaller j.external tid jt) (solo : ExitCaller s.external tid st)
    (jp : StartupCall.Pending j tid jt entry) (sp : StartupCall.Pending s tid st entry)
    (number : Engine.syscallNumber entry.context = ExitGroup.number)
    (off : tid ≠ pid1) (positive : 0 < tid.val) (active : Procs.ExitGroupCall.Active child j.external)
    (tables : Extra.KernelStop.ReleaseTables j.external) (jr : jt.robustHead = 0)
    (separate : ∀ id t, id ≠ tid → j.external.task? id = some t → t.space ≠ jt.space)
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded history s)
    (live : ∀ edge ∈ history, Ladder.exitStatus? edge.events = none)
    (one : s.external.tasks.toList = [(tid,st)]) (ordinary : st.process ≠ .namespaceInit)
    (sr : st.robustHead = 0) (files : TerminalFilesQuiet s.external st.fileTable)
    (step : Engine.step P j (.reply answers) = .next u es) :
    ∃ v ev, Engine.step P s (.reply answers) = .next v ev := by
  apply soloAccepted solo sp number safe hist live positive one ordinary sr files
  cases ran : Syscalls.execute j.external ExitGroup.number (Engine.syscallArguments entry.context) answers (Engine.cpuInfo P) with
  | ok r => exact acceptedJointPacket joint off active tables jr jp.phase jp.quiet positive separate ran
  | error stop =>
    obtain ⟨ref,hp,taskEq,entryEq⟩ := pendingSyscall?_of jp.current jp.found jp.phase
    simp only [Engine.step,jp.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,hp,
      Engine.replySyscall,Engine.seccompVerdict,taskEq,jp.filters,entryEq,number,ran] at step
    cases stop <;> contradiction

theorem jointAtIssue {h j w tid i mid finish events task entry}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (off : tid ≠ pid1)
    (user : KernelData.UserExecution j.external tid) (reg : j.external.userExecution? tid = some user)
    (ran : Attempt.run P j user i = .syscall mid) (step : Engine.step P j (.run i) = .next finish events)
    (pending : StartupCall.Pending finish tid task entry) :
    ∃ child, Nonempty (ExitCaller finish.external tid task) ∧ Procs.ExitGroupCall.Active child finish.external ∧
      Extra.KernelStop.ReleaseTables finish.external ∧ task.robustHead = 0 ∧
      ∀ id t, id ≠ tid → finish.external.task? id = some t → t.space ≠ task.space := by
  have mi := src.machine
  have root := Fields.Pid1.step_run inv mi step
  have sockets := Fields.Sockets.step_run inv mi step
  have actions := Fields.DefaultActions.step_run inv mi step
  have stop := KernelStop.run_step inv mi src.extra.stop src.extra.prefixRest.noStarting step
  obtain ⟨child,prior⟩ := mi.procs
  have attempt := ChildKept.attempt generatedPlatformFrame i user (.inr (.inl ran))
  have mf := (Procs.Facts.attempt generatedPlatformFrame i user (.inr (.inl ran)) prior).1
  simp only [Engine.step,user.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,reg,ran] at step
  cases callerAt : mid.external.userExecution? tid with
  | none => rw [callerAt] at step; contradiction
  | some caller =>
    rw [callerAt] at step; cases step
    let saved := SyscallEntry.mk (Machine.ThreadContext.capture mid)
    let newTask := {caller.task with phase := Task.Phase.syscall saved}
    let k := mid.external.setTask tid newTask
    have hit := TaskAt.lookup caller.toTaskAt
    have facts : Procs.Facts k child := Procs.syscall_issue_facts mf caller.selected hit
      (Procs.user_of_isUser caller.user) saved (fun eq => (off eq).elim)
    have selected := pending.found
    change k.task? tid = some task at selected
    have newRow : k.task? tid = some newTask := by simp [k,task?_setTask]
    have eq := Option.some.inj (selected.symm.trans newRow)
    subst task
    obtain ⟨p,group⟩ := Procs.row_process facts.tasks newRow
    have leader := facts.leaders _ _ newRow
    have ordinary : newTask.process ≠ .namespaceInit := by
      rw [leader]; intro eq; apply off; cases tid; cases eq; rfl
    refine ⟨child,⟨⟨p,pending.current,newRow,group,Procs.ExitGroupCall.members facts.leaders newRow,
      by simp [ProcessId.requireNotGlobalInit,ordinary]⟩⟩,
      ⟨⟨facts,root.noKvm,.of_process root.pid1Process actions,attempt.files.execs mi.childCalls.gate.noExec⟩,
       sockets,root.pid1Process,root.pid1Quiet⟩,
      ⟨stop.files,stop.ownership.1,stop.ownership.2,sockets,root.noKvm⟩,(stop.exitWork _ _ newRow).1,?_⟩
    intro id t ne row
    change k.task? id = some t at row
    rw [show k.task? id = mid.external.task? id by simp [k,task?_setTask,Ne.symm ne,ne]] at row
    obtain ⟨old,oldRow,oldFields⟩ := attempt.tasks _ _ row
    obtain ⟨orig,origRow,origFields⟩ := attempt.tasks _ _ hit
    change t.space ≠ caller.task.space
    intro same; apply KernelStop.separate_spaces inv mi ne oldRow origRow
    exact oldFields.1.symm.trans (same.trans origFields.1)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.ExitGroupPacket

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

theorem issuedLive {j finish tid i mid events} (jr : KernelData.UserExecution j.external tid)
    (registered : j.external.userExecution? tid = some jr) (ran : Attempt.run P j jr i = .syscall mid)
    (step : Engine.step P j (.run i) = .next finish events) : events = [] := by
  simp only [Engine.step,jr.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,registered,ran] at step
  split at step <;> try contradiction
  exact (Step.Result.next.inj step).2.symm

theorem afterIssue {loaded past s next i events} (hist : AdmittedEdges loaded past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (step : Engine.step P s (.run i) = .next next events) (silent : events = []) :
    let extended := past ++ [Edge.mk s (.run i) next events]
    AdmittedEdges loaded extended next ∧ ∀ e ∈ extended, Ladder.exitStatus? e.events = none := by
  intro extended
  refine ⟨(privconst% ProvableZdr.Gate.TraceProofs.DecisionReplay ProvableZdr.Gate.FrameProofs.append_edges)
    hist (show AdmittedEdges s [⟨s,.run i,next,events⟩] next from ⟨rfl,step,rfl⟩),?_⟩
  intro e member
  rcases List.mem_append.mp member with before | last
  · exact live e before
  · cases List.mem_singleton.mp last; rw [silent]; rfl

def EngineRunReplySite : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (ref : KernelData.PendingSyscall finish.external run.tid), ChildEngineEntry ref.entry →
      ∃ st, ChildSyscallSite run finish next ref.task st ref.entry

def EngineRunExitGroupPacket : Prop :=
  ∀ {h j w idx q i finish events run joint b req weights loaded past s mid next}
    {jr : KernelData.UserExecution j.external run.tid},
    Invariant installed h j w → SourceFacts h j → Recorded h idx q run joint →
    Current h idx q run.tid → childExecutable j run.tid = some 4 →
    runqLaunch gateElf b req weights run loaded →
    ProjectionPrefix run joint loaded run.steps past s → NextSource run past j s →
    j.external.userExecution? run.tid = some jr → Attempt.run P j jr i = .syscall mid →
    Engine.step P j (.run i) = .next finish events →
    Engine.step P s (.run i) = .next next events →
    RunSuccess run.tid run.sink soloPorts.sink (LiveOpen run.tid 7) finish next →
    ∀ (ref : KernelData.PendingSyscall finish.external run.tid), ChildEngineEntry ref.entry →
      (Engine.syscallNumber ref.entry.context).toNat = Llama2c.SYS_exit_group → ∀ ans u es,
      Engine.step P finish (.reply ans) = .next u es → ∃ v ev, Engine.step P next (.reply ans) = .next v ev

theorem engineRunExitGroupPacket (safe : Llama2c.PrefixConfined engineElf)
    (siteOfRun : EngineRunReplySite) : EngineRunExitGroupPacket := by
  intro h j w idx q i finish events run joint b req weights loaded past s mid next jr inv src rec cur engine launch pre source reg ran js ss post ref policy number ans u es step
  obtain ⟨st,site⟩ := siteOfRun inv src rec cur engine launch pre source reg ran js ss post ref policy
  have row := TaskAt.lookup jr.toTaskAt
  have user := Procs.user_of_isUser jr.user
  obtain ⟨hist,live⟩ := afterIssue pre.history.admitted
    (source.live _ row (by rw [Task.exitWork,user])) ss (issuedLive jr reg ran js)
  have lo := launch.2.1.child.1
  have off : run.tid ≠ pid1 := fun eq => (Nat.ne_of_gt lo) (congrArg Tid.val eq)
  obtain ⟨_,⟨jc⟩,active,tables,jrob,separate⟩ := ExitGroupPacket.jointAtIssue inv src off jr reg ran js site.joint
  have psafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have owners := (soloFactsAtPrefix launch safe hist live).1
  have srow := site.solo.found
  have leader := (owners.owner _ _ srow).2
  have ordinary : st.process ≠ .namespaceInit := fun eq => (Nat.ne_of_gt lo) (congrArg ProcessId.val (leader.symm.trans eq))
  obtain ⟨p,group,_⟩ := owners.group _ srow
  have one := owners.singleton srow
  let sc : ExitGroupPacket.ExitCaller next.external run.tid st := ⟨p,site.solo.current,srow,leader ▸ group,
    by simp [KernelData.threadsInOrder,one],by simp [ProcessId.requireNotGlobalInit,ordinary]⟩
  exact ExitGroupPacket.pairedAtSite jc sc site.joint site.solo (BitVec.eq_of_toNat_eq number) off (by omega)
    active tables jrob separate psafe hist live one ordinary ((soloRobustAtPrefixOf launch safe hist live).rows _ _ srow).1
    (soloTerminalFiles psafe hist live srow) step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
