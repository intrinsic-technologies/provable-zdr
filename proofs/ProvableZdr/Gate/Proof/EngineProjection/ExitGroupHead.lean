import ProvableZdr.Gate.Proof.EngineProjection.ExitGroupStages
import ProvableZdr.Gate.Proof.EngineProjection.MemoryStops
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitRows

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls

/-- A selected child is the sole member of its group. These two checks precede
both the staged and uninterrupted forms of the exit reply. -/
private structure ExitCaller (k : KernelData) (tid : Tid) (task : Task) where
  proc : LinuxUser.Process
  current : k.current = some tid
  found : k.task? tid = some task
  group : k.process? task.process = some proc
  members : k.threadsInOrder task.process = [(tid,task)]
  init : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok ()

private theorem exitCaller {h s w tid} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) : Nonempty (ExitCaller s.external tid call.task) := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,p⟩ := inv.sourceFacts.machine.procs
  obtain ⟨group,found⟩ := (KernelFrame.task_resources p.tasks row (by simp [Task.holdsResources,Task.exitWork,phase])).1
  have off : call.task.process ≠ .namespaceInit :=
    fun eq => image.1 (congrArg ProcessId.leaderTid ((p.leaders tid _ row).symm.trans eq))
  exact ⟨⟨group,cur,row,found,Procs.ExitGroupCall.members p.leaders row,by simp [ProcessId.requireNotGlobalInit,off]⟩⟩

private def unusableHead : List Answer → Bool
  | .yield :: _ | .value _ :: _ => false
  | _ => true

private def headError : List Answer → ReplyError
  | [] => .missing
  | _ => .invalid

/- lean-x86: `Exit.group` reads its yield through `Exit.YieldChoice.read`, which
leaves any other head unread, and the last holder through `Exit.LastHolderChoice.read`. -/
private theorem yieldRead (ctx : Context) : Exit.YieldChoice.read ctx =
    match ctx.answers with
    | .yield :: rest => .ok (.yields,{ctx with answers := rest})
    | _ => .ok (.runs,ctx) := by
  obtain ⟨k,answers,events,growths,cpu⟩ := ctx
  rcases answers with _ | ⟨a,rest⟩
  · rfl
  · cases a <;> rfl

private theorem yieldRead_value {k n rest events growths cpu} :
    Exit.YieldChoice.read ⟨k,.value n :: rest,events,growths,cpu⟩ =
      .ok (.runs,⟨k,.value n :: rest,events,growths,cpu⟩) :=
  yieldRead _

private theorem holderRead_nil {external holders k events growths cpu} :
    Exit.LastHolderChoice.read external holders ⟨k,[],events,growths,cpu⟩ = .error (.input .missing) := rfl

private theorem holderRead_unusable {external holders k a rest events growths cpu}
    (invalid : unusableHead (a :: rest) = true) :
    Exit.LastHolderChoice.read external holders ⟨k,a :: rest,events,growths,cpu⟩ = .error (.input .invalid) := by
  cases a <;> first | rfl | cases invalid

private theorem holderRead_value {external holders k n rest events growths cpu} :
    Exit.LastHolderChoice.read external holders ⟨k,.value n :: rest,events,growths,cpu⟩ =
      if admitted : (if n = 0 then external = true ∨ holders.length ≠ 1
          else external = false ∧ holders.any (·.val == n) = true)
        then .ok (⟨n,admitted⟩,⟨k,rest,events,growths,cpu⟩) else .error (.input .invalid) := by
  have unfolded : Exit.LastHolderChoice.read external holders ⟨k,.value n :: rest,events,growths,cpu⟩ =
      (if admitted : (if n = 0 then external = true ∨ holders.length ≠ 1
          else external = false ∧ holders.any (·.val == n) = true)
        then (pure ⟨n,admitted⟩ : SysM (Exit.LastHolderChoice external holders))
        else throw (.input .invalid)) ⟨k,rest,events,growths,cpu⟩ := by
    first
      | rfl
      | (simp only [Exit.LastHolderChoice.read,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,
          StateT.get,set,StateT.set,MonadStateOf.set,Except.bind]; rfl)
  rw [unfolded]
  by_cases admitted : (if n = 0 then external = true ∨ holders.length ≠ 1
      else external = false ∧ holders.any (·.val == n) = true)
  · first
      | ((rw [dif_pos admitted,dif_pos admitted]) <;> rfl)
      | (simp only [dif_pos admitted] <;> rfl)
  · first
      | ((rw [dif_neg admitted,dif_neg admitted]) <;> rfl)
      | (simp only [dif_neg admitted] <;> rfl)

private theorem holderRead_rejected {external holders k n rest events growths cpu}
    (rejected : ¬ (if n = 0 then external = true ∨ holders.length ≠ 1
      else external = false ∧ holders.any (·.val == n) = true)) :
    Exit.LastHolderChoice.read external holders ⟨k,.value n :: rest,events,growths,cpu⟩ = .error (.input .invalid) := by
  rw [holderRead_value,dif_neg rejected]

private theorem holderRead_admitted {external holders k n rest events growths cpu}
    (admitted : if n = 0 then external = true ∨ holders.length ≠ 1
      else external = false ∧ holders.any (·.val == n) = true) :
    Exit.LastHolderChoice.read external holders ⟨k,.value n :: rest,events,growths,cpu⟩ =
      .ok (⟨n,admitted⟩,⟨k,rest,events,growths,cpu⟩) := by
  rw [holderRead_value,dif_pos admitted]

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
      StateT.modifyGet,yieldRead,holderRead_nil,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,
      StateT.get,pure,StateT.pure,Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,StateT.lift]
  | cons a rest =>
    cases a <;> first | contradiction | simp [-BitVec.toNat_setWidth,headError,setKernel,set,StateT.set,MonadStateOf.set,modify,modifyGet,MonadStateOf.modifyGet,
      StateT.modifyGet,yieldRead,holderRead_unusable invalid,readAnswer,bind,StateT.bind,get,getThe,MonadStateOf.get,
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
  simp [startGroupExit,startGroupExitMembers,yieldRead,readAnswer,modifyKernel,setKernel,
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
    readAnswer,set,StateT.set,MonadStateOf.set,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,throw,throwThe,MonadExceptOf.throw,holds,other]
  generalize hF : Exit.beginThread _ tid task _ false = F
  have noExternal : F.tasks.toList.any (fun (_, t) =>
      t.process != task.process && t.holdsResources && t.space == task.space) = false := by
    rw [← hF]
    exact noOutsideHolder site (.exited (status.setWidth 8).toNat) entry phase quiet separate
  rw [yieldRead_value]
  simp only [StateT.bind,StateT.get,bind,Except.bind,pure,Except.pure]
  rw [holderRead_rejected (by
    intro admitted
    by_cases zero : last = 0
    · rw [if_pos zero] at admitted
      rcases admitted with user | single
      · exact absurd (user.symm.trans noExternal) (by decide)
      · exact single (by simp [holds])
    · rw [if_neg zero] at admitted
      exact absurd admitted.2 (by simp [holds,other,different,Ne.symm different]))]
  all_goals rfl

private theorem yieldResult {k tid task} (site : ExitCaller k tid task) (raw : RawArguments)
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

/-- Only a packet that leads with a last-thread ID can stop the engine
inside the uninterrupted exit stages. -/
theorem exitGroupHeadSafe {h s w tid answers} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = ExitGroup.number)
    (nonvalue : ∀ last rest, answers ≠ Answer.value last :: rest) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  obtain ⟨site⟩ := exitCaller inv image call
  let raw := Engine.syscallArguments call.entry.context
  rw [pendingResult inv call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external ExitGroup.number raw answers profileCpu with
    | .error err => .ofStop (.syscall ExitGroup.number.toNat) err
    | .ok r => Engine.completeSyscall P s tid r)
  by_cases invalid : unusableHead answers = true
  · have stop : Syscalls.execute s.external ExitGroup.number raw answers profileCpu =
        .error (.input (headError answers)) := by
      apply runOutcome_release_error _ _ (growingStacks (ExitGroup.execute _))
      apply growingStacks_run_error _ ⟨s.external,answers,[],none,profileCpu⟩ _ (rejectedHead site _ _ _ invalid)
      cases answers <;> exact fun _ _ _ _ => nofun
    rw [stop]; trivial
  · obtain ⟨rest,rfl⟩ : ∃ rest, answers = .yield :: rest := by
      cases answers with
      | nil => exact (invalid rfl).elim
      | cons a rest =>
        cases a <;> first | exact (invalid rfl).elim | exact ⟨_,rfl⟩ | exact (nonvalue _ _ rfl).elim
    rw [yieldResult site]
    by_cases empty : rest = []
    · rw [ite_eq_left empty]
      have input := pendingSite inv image call
      have staged := startGroupExit_task s.external tid call.task site.proc
        (.exited ((raw.arg1.setWidth 32).setWidth 8).toNat) call.entry site.found input.phase input.quiet tid
      apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
        inv.sourceFacts.machine.childCalls.rseq
      change (((startGroupExit _ _ _ _ _).task? tid).any (·.exitWork.isNone) || false) = false
      simp only [staged,ite_true,Option.any_some]; rfl
    · rw [ite_eq_right empty]; trivial

/-- A value packet for any other last thread is rejected, including zero:
the only resource holder in the child's address space is the child. -/
theorem exitGroupWrongLastSafe {h s w tid last rest} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = ExitGroup.number) (other : last ≠ tid.val) :
    Quiet.SafeResult (Engine.step P s (.reply (.value last :: rest))) := by
  obtain ⟨site⟩ := exitCaller inv image call
  have input := pendingSite inv image call
  let raw := Engine.syscallArguments call.entry.context
  have failed := wrongLast site (raw.arg1.setWidth 32) last rest profileCpu other call.entry input.phase input.quiet
    (fun _ _ distinct row => Extra.KernelStop.separate_spaces inv inv.sourceFacts.machine distinct row site.found)
  have stop : Syscalls.execute s.external ExitGroup.number raw (.value last :: rest) profileCpu = .error (.input .invalid) := by
    apply runOutcome_release_error _ _ (growingStacks (ExitGroup.execute _))
    exact growingStacks_run_error _ ⟨s.external,.value last :: rest,[],none,profileCpu⟩ _ failed (fun _ _ _ _ => nofun)
  rw [pendingResult inv call pending,number,stop]; trivial

private def committed (k : KernelData) (tid : Tid) (task : Task) (proc : LinuxUser.Process)
    (status : ExitStatus) : KernelData :=
  let actual := proc.groupExit.getD status
  let filtered := {k with pendingExecs := k.pendingExecs.filter (fun id _ => !(k.task? id).any (fun (t : Task) => t.process == task.process))}
  Exit.beginThread (filtered.modifyProcess task.process fun p => {p with groupExit := some actual}) tid task actual false

private theorem committedTables {k tid task} (site : ExitCaller k tid task) (status : ExitStatus)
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

private theorem committedActive {k tid task child} (site : ExitCaller k tid task) (status : ExitStatus)
    (off : tid ≠ pid1) (active : Procs.ExitGroupCall.Active child k) :
    Procs.ExitGroupCall.Active child {committed k tid task site.proc status with current := none} := by
  let ctx : Context := ⟨k,[],[],none,{}⟩
  apply Procs.ExitGroupCall.commit (ctx := ctx) (last := {ctx with kernel := committed k tid task site.proc status})
    (status := status) (ids := [(tid,task)]) active site.found off
  rw [Files.commit_group_eq]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,ctx,site.group,site.members]
  rfl

private theorem valueHead {k tid task} (site : ExitCaller k tid task) (status : BitVec 32)
    (rest : List Answer) (cpu : CpuInfo) (entry : SyscallEntry) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (positive : 0 < tid.val)
    (separate : ∀ other t, other ≠ tid → k.task? other = some t → t.space ≠ task.space)
    {next events} (stages : (Exit.runStages tid (clear := some false)).run
      ⟨committed k tid task site.proc (.exited (status.setWidth 8).toNat),rest,[],some [],cpu⟩ =
      .ok ((),⟨next,rest,events,some [],cpu⟩)) :
    (Exit.group status).run ⟨k,.value tid.val :: rest,[],some [],cpu⟩ =
      .ok (.exits,⟨next,rest,events,some [],cpu⟩) := by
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
    readAnswer,set,StateT.set,MonadStateOf.set,bind,StateT.bind,get,getThe,
    MonadStateOf.get,StateT.get,pure,StateT.pure,Except.bind,Except.pure,nz,holds]
  generalize hF : Exit.beginThread _ tid task _ false = F
  have noExternal : F.tasks.toList.any (fun (_, t) =>
      t.process != task.process && t.holdsResources && t.space == task.space) = false := by
    rw [← hF]
    exact noOutsideHolder site (.exited (status.setWidth 8).toNat) entry phase quiet separate
  rw [yieldRead_value]
  simp only [StateT.bind,StateT.get,bind,Except.bind,pure,Except.pure]
  rw [holderRead_admitted (by
    rw [if_neg (by omega : tid.val ≠ 0)]
    exact ⟨noExternal,by simp [holds]⟩)]
  simp only [bne_self_eq_false]
  change committed k tid task site.proc (.exited (status.setWidth 8).toNat) = F at hF
  rw [hF] at stages
  dsimp only [StateT.run] at stages
  rw [stages]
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

/-- The caller-selected value runs enter, cleanup, release and notification.
Any answers left after notification are rejected by the syscall packet decoder. -/
theorem exitGroupValueSafe {h s w tid rest} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = ExitGroup.number) :
    Quiet.SafeResult (Engine.step P s (.reply (.value tid.val :: rest))) := by
  obtain ⟨site⟩ := exitCaller inv image call
  let src := inv.sourceFacts
  obtain ⟨child,facts⟩ := src.machine.procs
  let raw := Engine.syscallArguments call.entry.context
  let arg := raw.arg1.setWidth 32
  let status := ExitStatus.exited (arg.setWidth 8).toNat
  let k := committed s.external tid call.task site.proc status
  let actual := site.proc.groupExit.getD status
  let work : Task.ExitWork := ⟨actual,.cleanup,none,none,false⟩
  let t := Rseq.clear {call.task with phase := .exiting work, pendingSignals := []}
  have input := pendingSite inv image call
  have queued : k.task? tid = some t := by
    have eq := startGroupExit_task s.external tid call.task site.proc status call.entry site.found input.phase input.quiet tid
    change k.task? tid = (if tid = tid then some t else s.external.task? tid) at eq
    simpa only [ite_true] using eq
  have tables : Extra.KernelStop.ReleaseTables s.external :=
    ⟨src.extra.stop.files,src.extra.stop.ownership.1,src.extra.stop.ownership.2,
      src.machine.sockets,⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩⟩
  obtain ⟨next,events,idle,gone,stages⟩ := ExitGroupStages.finish
    (committedActive site status image.1 (.of_machine src.machine facts))
    (committedTables site status input.quiet tables) image.1 queued (src.extra.stop.exitWork _ _ site.found).1
    actual rfl rest profileCpu
  have positive : 0 < tid.val := by
    have valid := facts.tasks
    simp only [KernelData.tasksValid,Bool.and_eq_true] at valid
    have row := List.all_eq_true.mp valid.2 (tid,call.task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr site.found)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at row
    exact row.1.1.1.1.1.1.1
  have rawRun := valueHead site arg rest profileCpu call.entry input.phase input.quiet positive
    (fun _ _ diff hit => Extra.KernelStop.separate_spaces inv src.machine diff hit site.found) stages
  let body := ExitGroup.execute arg
  have ran := withDriverReleaseOnReturn_run_exits (growingStacks body) _ _
    (growingStacks_run_ok body ⟨s.external,.value tid.val :: rest,[],none,profileCpu⟩ _ _ rawRun)
  have packet : Syscalls.execute s.external ExitGroup.number raw (.value tid.val :: rest) profileCpu =
      if rest = [] then .ok ⟨.exits,next,events⟩ else .error (.input .extra) := by
    change runOutcome _ _ (withDriverReleaseOnReturn (growingStacks body)) _ = _
    simp only [runOutcome,StateT.run] at ran ⊢
    rw [ran]
    cases rest <;> rfl
  rw [pendingResult inv call pending,number,packet]
  by_cases empty : rest = []
  · rw [ite_eq_left empty]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe) src.machine.childCalls.rseq
    change ((next.task? tid).any (·.exitWork.isNone) || next.current.isSome) = false
    simp [idle,gone]
  · rw [ite_eq_right empty]; trivial

theorem exitGroupSafe {h s w tid answers} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = ExitGroup.number) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  by_cases value : ∃ last rest, answers = Answer.value last :: rest
  · obtain ⟨last,rest,rfl⟩ := value
    by_cases same : last = tid.val
    · subst last; exact exitGroupValueSafe inv image call pending number
    · exact exitGroupWrongLastSafe inv image call pending number same
  · exact exitGroupHeadSafe inv image call pending number (fun last rest eq => value ⟨last,rest,eq⟩)

end ProvableZdr.Gate.Proof.EngineProjectionCases
