import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.IOFront
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTrapFiles
import ProvableZdr.Gate.LinuxLemmas.TerminalFiles

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls Extra.EngineReplay

/-- The inline fatal worker threads its caller's packet and event prefix
through the memory-free enter, cleanup and release stages. -/
private theorem runEnter (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (events : List Event) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))} (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entering : work.pfExiting = false)
    (status : ((k.process? task.process).bind (·.groupExit)).getD work.status = work.status) :
    (Exit.advance work).run ⟨k, answers, events, growths, cpu⟩ =
      .ok (.exits, ⟨enterExit k tid work, answers, events, growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, enterExit, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entering, status, modifyKernel, setKernel, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

private theorem runCleanupWithGrowths (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (events : List Event) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))} (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entered : work.pfExiting = true) (robust : task.robustHead = 0)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, events, growths, cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .release, answers, events, growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, finishExitStage, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entered, Exit.cleanup, Exit.robustCleanup, robust,
    Exit.mmShared, alone, modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

private theorem stagesNotify (t : Tid) (queued k₁ k₂ k₃ : KernelData)
    (clear : Option Bool) (answers : List Answer) (events : List Event) (growths : Option (List (AddressSpaceId × Nat)))
    (cpu : CpuInfo)
    {w₀ w₁ w₂ w₃ : Task.ExitWork}
    (f₀ : (queued.task? t).bind Task.exitWork = some w₀)
    (f₁ : (k₁.task? t).bind Task.exitWork = some w₁)
    (f₂ : (k₂.task? t).bind Task.exitWork = some w₂)
    (f₃ : (k₃.task? t).bind Task.exitWork = some w₃)
    (enter : ((queued.task? t).bind Task.exitWork).any (fun w => w.childTidStore.isSome || !w.pfExiting) = true)
    (entered : ((k₁.task? t).bind Task.exitWork).any (fun w => w.childTidStore.isSome || !w.pfExiting) = false)
    (s₁ : ((k₁.task? t).bind Task.exitWork).any (·.stage == .cleanup) = true)
    (s₂ : ((k₂.task? t).bind Task.exitWork).any (·.stage == .release) = true)
    (s₃ : ((k₃.task? t).bind Task.exitWork).any (·.stage == .notify) = true)
    (a₀ : (Exit.advance w₀ clear).run ⟨{queued with current := some t}, answers, events, growths, cpu⟩ =
      .ok (.exits, ⟨k₁, answers, events, growths, cpu⟩))
    (a₁ : (Exit.advance w₁ clear).run ⟨{k₁ with current := some t}, answers, events, growths, cpu⟩ =
      .ok (.exits, ⟨k₂, answers, events, growths, cpu⟩))
    (a₂ : (Exit.advance w₂ clear).run ⟨{k₂ with current := some t}, answers, events, growths, cpu⟩ =
      .ok (.exits, ⟨k₃, answers, events, growths, cpu⟩))
    :
    (Exit.runStages t [.cleanup, .release, .notify] clear).run ⟨queued, answers, events, growths, cpu⟩ =
      ((Exit.advance w₃ clear).run ⟨{k₃ with current := some t}, answers, events, growths, cpu⟩).map
        (fun result => ((),result.2)) := by
  dsimp only [StateT.run] at a₀ a₁ a₂
  simp only [f₀, f₁, f₂, f₃, Option.any_some] at enter entered s₁ s₂ s₃
  simp at enter entered s₁ s₂ s₃
  cases last : (Exit.advance w₃ clear).run ⟨{k₃ with current := some t}, answers, events, growths, cpu⟩
  all_goals dsimp only [StateT.run] at last
  all_goals simp [Exit.runStages, f₀, f₁, f₂, f₃, enter, entered.1, entered.2, s₁, s₂, s₃, setKernel, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, bind, StateT.bind, get, getThe,
    MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, Except.bind, Except.pure, a₀, a₁, a₂, last, Except.map]

private theorem beforeNotify {k : KernelData} {t task proc status} (ans : List Answer) (ev : List Event) (fg : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (located : k.task? t = some task) (alone : k.tasks.toList = [(t,task)])
    (files : TerminalFilesQuiet k task.fileTable)
    (phase : task.phase = .exiting (stagedWork proc status .enter)) (robust : task.robustHead = 0)
    (group : ((k.process? task.process).bind (·.groupExit)).getD (proc.groupExit.getD status) =
      proc.groupExit.getD status) :
    ∃ dst fin, dst.current = some t ∧ dst.task? t = some fin ∧ dst.tasks.toList = [(t,fin)] ∧
      fin.phase = .exiting (stagedWork proc status (.stage .notify)) ∧ fin.process = task.process ∧
      dst.processes = k.processes ∧
      (Exit.runStages t).run ⟨k,ans,ev,fg,cpu⟩ =
        ((Exit.advance (stagedWork proc status (.stage .notify))).run ⟨dst,ans,ev,fg,cpu⟩).map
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
  refine ⟨{release with current := some t},updated .notify,rfl,third,list₃,rfl,rfl,rfl,?_⟩
  apply stagesNotify t k enter clean release none ans ev fg cpu (w₀ := work .enter)
    (w₁ := work (.stage .cleanup)) (w₂ := work (.stage .release)) (w₃ := work (.stage .notify))
  any_goals simp [located,phase,first,second,third,updated,work,Task.exitWork,stagedWork]
  · exact runEnter
      _ t task _ ans ev cpu rfl located phase rfl rfl rfl group
  · exact runCleanupWithGrowths
      _ t _ _ ans ev cpu rfl first rfl rfl rfl rfl robust list₁
  · -- lean-x86: the release arm matches on `releaseDeparted` and installs the result
    -- with `setReleased`, which emits `releaseOutputs` of the state's kernel (none: same sockets).
    have terminal : release.releaseDeparted [updated .release] = .ok release :=
      releaseDeparted_terminal (k := release) (departed := [updated .release])
        (by simp [list₃,updated,Task.holdsResources,Task.exitWork,work,stagedWork])
    have silent : KernelData.releaseOutputs {clean with current := some t} release = [] :=
      KernelData.releaseOutputs_of_sockets (by first | rfl | simp [release,finishExitStage])
    change (Exit.advance (work (.stage .release)) none).run
      ⟨{clean with current := some t},ans,ev,fg,cpu⟩ = .ok (.exits,⟨release,ans,ev,fg,cpu⟩)
    rw [exit_release_run {clean with current := some t} t (updated .release) (work (.stage .release)) none ans ev fg cpu rfl second rfl]
    rw [show (finishExitStage {clean with current := some t} t _ .notify).releaseDeparted _ = _
      from terminal]
    simp only [setReleased_run]
    rw [silent]
    all_goals first | rfl | (simp only [List.append_nil]; rfl) | simp [Except.map]

private theorem noGrowthStages {c : Context} {tid task proc} (status : ExitStatus)
    (row : c.kernel.task? tid = some task) (alone : c.kernel.tasks.toList = [(tid,task)])
    (phase : FatalSource task.phase) (group : c.kernel.process? task.process = some proc)
    (ordinary : task.process ≠ .namespaceInit) (robust : task.robustHead = 0)
    (files : TerminalFilesQuiet c.kernel task.fileTable) {i a n r}
    (bad : (Exit.runStages tid).run {c with kernel := startGroupExit c.kernel tid task proc status} =
      .error (.input (.grewStack i a n r))) : False := by
  obtain ⟨k,ans,ev,fg,cpu⟩ := c
  dsimp only at *
  let queued := startGroupExit k tid task proc status
  let updated := {task with phase := .exiting (stagedWork proc status .enter), pendingSignals := [], rseq := none, rseqNotify := false}
  let marked := {proc with groupExit := some (proc.groupExit.getD status)}
  obtain ⟨found,list,pg⟩ := soloGroupStart row alone phase group status
  have stored := (KernelFrame.Stored.groupExit k task.process proc status [(tid,task)]).fields
  have tables : queued.fileTables = k.fileTables := by
    simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.fileTables stored
  have opened : queued.openFiles = k.openFiles := by
    simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.openFiles stored
  have socks : queued.sockets = k.sockets := by
    simpa only [KernelFrame.storage,queued,startGroupExit] using congrArg KernelData.sockets stored
  have quiet : TerminalFilesQuiet queued updated.fileTable := trivial
  obtain ⟨dst,last,cur,atEnd,one,endPhase,pid,groups,stages⟩ := beforeNotify ans ev fg cpu
    (task := updated) (k := queued) (proc := proc) (status := status) found list quiet rfl robust
    (by rw [pg]; rfl)
  have lastGroup : dst.process? last.process = some marked := by
    change dst.processes.get? last.process = _
    rw [groups,pid]; exact pg
  have off : last.process ≠ .namespaceInit := pid ▸ ordinary
  rw [stages] at bad
  cases result : (Exit.advance (stagedWork proc status (.stage .notify))).run ⟨dst,ans,ev,fg,cpu⟩ with
  | ok pair => rw [result] at bad; cases pair; cases bad
  | error err =>
    rw [result] at bad
    cases bad
    let ctx : Context := ⟨dst,ans,ev,fg,cpu⟩
    let retired := retireExitTask dst tid last.process
    have empty := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retired_empty) dst tid last atEnd one
    obtain ⟨f,_,lookup⟩ := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.ProcessesKept.retire)
      dst tid last.process last.process
    have entry : retired.process? last.process = some (f marked) := by rw [lookup,lastGroup]; rfl
    obtain ⟨adopted,q,reparent,gone,found,_,_,_⟩ := reparent_last_ordinary retired tid last (f marked)
      ctx empty entry (by simp [ProcessId.requireNotGlobalInit,off]) (fun bad => (off bad).elim)
    have list := List.isEmpty_iff.mp (Std.TreeMap.isEmpty_toList.trans gone)
    have check : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) adopted last.process).run ctx = .ok ((),ctx) := by
      rw [Files.check_init_exit_eq]
      simp [ProcessId.requireNotGlobalInit,off]; rfl
    have currentTask : dst.currentTask? = some last := by simp [KernelData.currentTask?,cur,atEnd]
    simp only [Exit.advance,getCurrent,getCurrentTask,cur,currentTask,stagedWork,
      StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at result
    simp only [retired,retireExitTask] at reparent
    rw [reparent] at result
    simp only [bind,Except.bind,list,List.any_nil,Bool.false_eq_true,ite_false] at result
    simp only [StateT.bind,StateT.run] at check result
    rw [check] at result
    simp only [bind,Except.bind,found,finishProcess_last adopted _ q _ _ found gone] at result
    cases parent : q.parentThread.isSome <;> simp only [parent,Bool.false_eq_true,ite_false,ite_true] at result
    · cases ep : q.externalParent.isNone <;> rw [ep] at result <;> cases result
    · cases result

/-- A sole pending ordinary task can only perform inline memory-free exit
work while delivering a fatal SIGPIPE. Deferred work ends the raw call. -/
theorem fatalNoGrowth {c : Context} {tid task proc} (status : ExitStatus)
    (row : c.kernel.task? tid = some task) (alone : c.kernel.tasks.toList = [(tid,task)])
    (phase : FatalSource task.phase) (group : c.kernel.process? task.process = some proc)
    (ordinary : task.process ≠ .namespaceInit) (files : TerminalFilesQuiet c.kernel task.fileTable)
    {i a n r} (bad : (Exit.fatal task.process status).run c = .error (.input (.grewStack i a n r))) : False := by
  obtain ⟨k,ans,ev,fg,cpu⟩ := c
  dsimp only at *
  have members : k.threadsInOrder task.process = [(tid,task)] := by simp [KernelData.threadsInOrder,alone]
  revert bad
  have permitted : task.process.requireNotGlobalInit k.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,ordinary]
  simp only [Exit.fatal,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.run,Except.bind,Except.pure]
  conv => lhs; lhs; arg 2; whnf
  generalize h : ProcessId.requireNotGlobalInit _ _ = res
  rw [permitted] at h
  subst res
  conv => lhs; lhs; arg 2; whnf
  dsimp only
  conv => lhs; lhs; arg 2; whnf
  simp only [group,members,modifyKernel,setKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
    pure,StateT.pure,Except.bind,Except.pure,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet]
  split
  · rename_i all
    have robust := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2) (tid,task) (by simp)
    simp only [Bool.and_eq_true,beq_iff_eq] at robust
    simp only [List.forIn_cons,List.forIn_nil,bind,StateT.bind,pure,StateT.pure,Except.bind,Except.pure]
    cases tried : (Exit.runStages tid).run ⟨startGroupExit k tid task proc status,ans,ev,fg,cpu⟩ with
    | error err =>
      dsimp only [StateT.run] at tried
      erw [tried]
      intro eq
      cases eq
      exact noGrowthStages (c := ⟨k,ans,ev,fg,cpu⟩) status row alone phase group ordinary robust.1.1 files tried
    | ok pair =>
      dsimp only [StateT.run] at tried; erw [tried]; cases pair; intro eq; cases eq
  · intro eq; cases eq

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
