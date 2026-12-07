import ProvableZdr.Llama2c.MapWeights.KilledFrame

/-! The immediate fatal handler runs the four stages in one decision. Reuse
    the raw stage equations of LinuxUserProofs.VM.ExitStaged to identify the
    final kernel's observed fields as well as its exit event and empty task table. -/

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM

/-- The information about other processes used by the notify stage. -/
private def family (p : LinuxUser.Process) := (p.parentThread,p.groupExit)

private theorem retiredFamily (k : KernelData) (t : Tid) (pid q : ProcessId) :
    ((retireExitTask k t pid).process? q).map family = (k.process? q).map family := by
  let view (u : KernelData) := (u.process? q).map family
  have mod (u : KernelData) (f : LinuxUser.Process → LinuxUser.Process) (keeps : ∀ p, family (f p) = family p) :
      view (u.modifyProcess pid f) = view u := by
    simp only [view,KernelData.modifyProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify]
    split
    · rename_i eq
      have same : pid = q := Std.LawfulEqCmp.eq_of_compare eq
      subst q
      rw [Option.map_map]
      exact congrArg (fun g => (u.processes[pid]?).map g) (funext keeps)
    · rfl
  have signal : view (k.retireSignalTarget pid t) = view k := by
    unfold KernelData.retireSignalTarget; split
    · rfl
    · apply mod; intro p; rfl
  have leader (u : KernelData) : view (u.rememberLeader pid) = view u := by
    unfold KernelData.rememberLeader; simp only [Id.run]; split
    · apply mod; intro p; rfl
    · rfl
  unfold retireExitTask; split
  · exact (leader _).trans signal
  · exact signal

private theorem noChildrenAfter {k : KernelData} {t pid} (before : k.childrenOf t = []) :
    (retireExitTask k t pid).childrenOf t = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨q,p⟩ member
  have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have pair := retiredFamily k t pid q
  rw [show (retireExitTask k t pid).process? q = some p from hit] at pair
  cases old : k.process? q with
  | none => rw [old] at pair; contradiction
  | some prior =>
    rw [old] at pair
    have parent := congrArg Prod.fst (Option.some.inj pair)
    have was := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr old
    have none := List.filterMap_eq_nil_iff.mp before (q,prior) was
    change p.parentThread = prior.parentThread at parent
    change (if p.parentThread == some t then some q else Option.none) = Option.none
    rw [parent]
    exact none

private theorem notifyInputs {k : KernelData} {t : Tid} {work : Task.ExitWork}
    (h : ExitingAlone k t work) {task : Task} (hit : k.task? t = some task)
    (outside : task.process ≠ .namespaceInit) :
    ExitNamespaceReady (retireExitTask k t task.process) task.process ∧
    (retireExitTask k t task.process).childrenOf t = [] ∧
    (retireExitTask k t task.process).tasks.toList = [] ∧
    ∃ proc, (retireExitTask k t task.process).process? task.process = some proc ∧
      proc.parentThread = none ∧ proc.groupExit = some work.status := by
  obtain ⟨old,found,_,alone,_,_,group,lookup,modeled,status⟩ := h.task
  cases Option.some.inj (found.symm.trans hit)
  refine ⟨.inl outside, noChildrenAfter h.children, ?_, ?_⟩
  · have size : k.tasks.size = 1 := by rw [← Std.TreeMap.length_toList,alone]; rfl
    have has := Std.TreeMap.contains_iff_mem.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hit))
    apply List.isEmpty_iff.mp
    rw [Std.TreeMap.isEmpty_toList,(retireData k t task.process).2]
    simp [size,has]
  · have pair := retiredFamily k t task.process task.process
    rw [lookup] at pair
    cases found : (retireExitTask k t task.process).process? task.process with
    | none => rw [found] at pair; contradiction
    | some p =>
      rw [found] at pair
      have same := Option.some.inj pair
      exact ⟨p,rfl,(congrArg Prod.fst same).trans modeled,(congrArg Prod.snd same).trans status⟩

private theorem aloneModify (k : KernelData) (tid : Tid) (task : Task) (f : Task → Task)
    (found : k.task? tid = some task) (alone : k.tasks.toList = [(tid, task)]) :
    (k.modifyTask tid f).tasks.toList = [(tid, f task)] := by
  have length : (k.modifyTask tid f).tasks.toList.length = 1 := by
    rw [Std.TreeMap.length_toList]
    change (k.tasks.modify tid f).size = 1
    rw [Std.TreeMap.size_modify, ← Std.TreeMap.length_toList, alone]
    rfl
  have selected : (k.modifyTask tid f).task? tid = some (f task) := by
    rw [task?_modifyTask]
    simp [found]
  have member := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr selected
  obtain ⟨pair, list⟩ := List.length_eq_one_iff.mp length
  rw [list, List.mem_singleton] at member
  rw [list, member]

private theorem runCleanupWithGrowths (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))} (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entered : work.pfExiting = true) (robust : task.robustHead = 0)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .release, answers, [], growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, finishExitStage, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entered, Exit.cleanup, Exit.robustCleanup, robust,
    Exit.mmShared, alone, modifyKernel, setKernel, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, StateT.run, Except.bind, Except.pure, modify, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet]

private theorem runEnter (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))} (current : k.current = some tid)
    (found : k.task? tid = some task) (_phase : task.phase = .exiting work)
    (stage : work.stage = .cleanup) (child : work.childTidStore = none)
    (entering : work.pfExiting = false)
    (status : ((k.process? task.process).bind (·.groupExit)).getD work.status = work.status) :
    (Exit.advance work).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨enterExit k tid work, answers, [], growths, cpu⟩) := by
  have currentTask : k.currentTask? = some task := by
    simp [KernelData.currentTask?, current, found]
  simp [Exit.advance, enterExit, getCurrent, getCurrentTask, current, currentTask,
    stage, child, entering, status, modifyKernel, setKernel, bind,
    StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run,
    Except.bind, Except.pure, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

private theorem runReleaseWithGrowths (k : KernelData) (tid : Tid) (task : Task)
    (work : Task.ExitWork) (answers : List Answer) (cpu : CpuInfo) {growths : Option (List (AddressSpaceId × Nat))}
    (current : k.current = some tid) (found : k.task? tid = some task)
    (_phase : task.phase = .exiting work) (stage : work.stage = .release)
    (alone : k.tasks.toList = [(tid, task)]) :
    (Exit.advance work).run ⟨k, answers, [], growths, cpu⟩ =
      .ok (.exits, ⟨finishExitStage k tid work .notify, answers, [], growths, cpu⟩) := by
  have list : (finishExitStage k tid work .notify).tasks.toList =
      [(tid, { task with phase := .exiting { work with stage := .notify } })] :=
    aloneModify k tid task _ found alone
  have released : (finishExitStage k tid work .notify).releaseDeparted [task] =
      .ok (finishExitStage k tid work .notify) :=
    releaseDeparted_terminal (by simp [list, Task.holdsResources, Task.exitWork])
  have outputs := setReleased_sameSockets ⟨k, answers, [], growths, cpu⟩
    (finishExitStage k tid work .notify) rfl
  simp only [exit_release_run k tid task work none answers [] growths cpu current found stage,
    released, outputs, Except.map] <;> rfl

theorem immediateStages {k : KernelData} {t : Tid} {initial : Task.ExitWork}
    (queued : ExitingAlone k t initial) (stage : initial.stage = .cleanup)
    (entering : initial.pfExiting = false) {original : Task} (located : k.task? t = some original)
    (outside : original.process ≠ .namespaceInit) :
    ∃ final : KernelData,
      (Exit.runStages t).run ⟨k, [], [], none, {}⟩ =
        .ok ((), ⟨final, [], [.exit original.process initial.status], none, {}⟩) ∧
      (∀ u, final.task? u = none) ∧ observed final = observed k := by
  let work := {initial with pfExiting := true}
  let entered := enterExit {k with current := some t} t initial
  let task := {original with phase := .exiting work}
  have h : ExitingAlone entered t work :=
    (queued.schedule.finish (work' := work) (by simp [nextExitWork, stage, entering, work])).1
  have found : entered.task? t = some task := by
    change (({k with current := some t} : KernelData).modifyTask t _).task? t = _
    rw [task?_modifyTask, ite_eq_left rfl]
    change (k.task? t).map _ = _
    rw [located]; rfl
  let k₂ := finishExitStage {entered with current := some t} t work .release
  let w₂ := {work with stage := .release}
  let k₃ := finishExitStage {k₂ with current := some t} t w₂ .notify
  obtain ⟨task₁, f₁, ph₁, l₁, robust, _⟩ := h.task
  have sameTask : task₁ = task := Option.some.inj (f₁.symm.trans found)
  subst task₁
  have h₂ : ExitingAlone k₂ t w₂ :=
    (h.schedule.finish (work' := w₂) (by simp [nextExitWork, work, stage, nextExitStage, w₂])).1
  have h₃ := (h₂.schedule.finish (work' := {w₂ with stage := .notify}) rfl).1
  obtain ⟨task₂, f₂, ph₂, l₂, _⟩ := h₂.task
  obtain ⟨task₃, f₃, ph₃, _⟩ := h₃.task
  change k₃.task? t = some task₃ at f₃
  have pid : task₃.process = task.process := by
    have k₃p := finishExitStage_taskProcess {k₂ with current := some t} t w₂ .notify
    have k₂p := finishExitStage_taskProcess {entered with current := some t} t work .release
    change (k₃.task? t).map _ = (k₂.task? t).map _ at k₃p
    change (k₂.task? t).map _ = (entered.task? t).map _ at k₂p
    exact Option.some.inj (by simpa only [f₃, found, Option.map_some] using k₃p.trans k₂p)
  have f₃' : ({k₃ with current := some t} : KernelData).task? t = some task₃ := f₃
  obtain ⟨ready, noChildren, noTasks, proc, group, modeled, committed⟩ := notifyInputs h₃.schedule f₃' (pid ▸ outside)
  let retired := retireExitTask {k₃ with current := some t} t task₃.process
  let final := finishLoneExit retired task₃.process work.status work.status
  change proc.groupExit = some work.status at committed
  change retired.tasks.toList = [] at noTasks
  have publish : retired.finishProcess task₃.process (proc.groupExit.getD work.status)
      (if t == task₃.process.leaderTid then work.status else proc.groupExit.getD work.status) =
      .ok (final, [.exit task₃.process work.status]) := by
    rw [committed]
    simp only [Option.getD_some, ite_self]
    exact finishProcess_lone _ _ _ _ _ group modeled noTasks
  refine ⟨final, ?_, ?_, ?_⟩
  · change (Exit.runStages t).run _ = .ok ((), ⟨final, [], [.exit task.process work.status], none, {}⟩)
    rw [← pid]
    obtain ⟨first, ff, phase, _, _, _, parent, initialGroup, _, status⟩ := queued.task
    rw [located] at ff
    cases ff
    apply runStages_four t k entered k₂ k₃ final _ none [] none {} (w₀ := initial) (w₁ := work) (w₂ := w₂) (w₃ := {work with stage := .notify})
    · simp [located, Task.exitWork, phase]
    · simp [found, Task.exitWork, ph₁]
    · simp [f₂, Task.exitWork, ph₂]
    · simp [show k₃.task? t = some task₃ from f₃, Task.exitWork, ph₃, w₂]
    · simp [located, Task.exitWork, phase, entering]
    · simp [found, Task.exitWork, ph₁, work, queued.store]
    · simp [found, Task.exitWork, ph₁, work, stage]
    · simp [f₂, Task.exitWork, ph₂, w₂]
    · simp [show k₃.task? t = some task₃ from f₃, Task.exitWork, ph₃, w₂]
    · apply runEnter ({k with current := some t} : KernelData) t original initial [] {} rfl located phase stage queued.store entering
      change ((k.process? original.process).bind _).getD _ = _
      rw [initialGroup]; simp [status]
    · exact runCleanupWithGrowths _ t task work [] {} rfl found ph₁ stage h.store rfl robust l₁
    · exact runReleaseWithGrowths _ t task₂ w₂ [] {} rfl f₂ ph₂ rfl l₂
    · exact exit_notify_run _ t task₃ proc {work with stage := .notify} none [] {} rfl f₃' ph₃
        rfl ready noChildren noTasks group final _ publish _
  · intro u
    cases located : final.task? u with
    | none => rfl
    | some other =>
      have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr located
      change (u, other) ∈ retired.tasks.toList at hm
      simp only [noTasks, List.not_mem_nil] at hm
  · exact (retireData {k₃ with current := some t} t task₃.process).1

end ProvableZdr.Llama2c.MapWeights.FaultExit
