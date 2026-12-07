import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Contracts.Boot.Replies

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

private theorem separate_mm {h s w tid t} (inv : Invariant installed h s w) (mi : MachineInv s)
    (found : s.external.task? tid = some t) : Exit.mmShared s.external tid t = false := by
  apply List.any_eq_false.mpr
  rintro ⟨id,other⟩ member
  by_cases same : id = tid
  · simp [same]
  · have row : s.external.task? id = some other := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    simp [separate_spaces inv mi same row found]

private def advanceCleanup (k : KernelData) (tid : Tid) (next : Task.ExitWork) : KernelData :=
  {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none}

/-- The first accepted cleanup enters do_exit. The second releases a zero
robust head in a private address space and advances to the release stage. -/
private theorem cleanup_run {c : Context} {tid task work}
    (selected : c.kernel.current = some tid) (found : c.kernel.task? tid = some task)
    (stage : work.stage = .cleanup) (store : work.childTidStore = none)
    (robust : task.robustHead = 0) (privateMM : Exit.mmShared c.kernel tid task = false) :
    ∃ next, next.wait = work.wait ∧ next.childTidStore = none ∧ next.stage ≠ .notify ∧
      (Exit.advance work).run c = .ok (.exits,{c with kernel := advanceCleanup c.kernel tid next}) := by
  have current : c.kernel.currentTask? = some task := by simp [KernelData.currentTask?,selected,found]
  cases entering : work.pfExiting with
  | false =>
    let status := ((c.kernel.process? task.process).bind (·.groupExit)).getD work.status
    refine ⟨{work with status,pfExiting := true},rfl,store,?_,?_⟩
    · simp [stage]
    · simp [Exit.advance,getCurrent,selected,getCurrentTask,current,stage,store,entering,
        advanceCleanup,status,get,getThe,MonadStateOf.get,StateT.get,modifyKernel,setKernel,modify,modifyGet,
        MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,pure,StateT.pure,StateT.run,Except.bind,Except.pure]
  | true =>
    refine ⟨{work with stage := .release},rfl,store,(fun eq => by cases eq),?_⟩
    simp [Exit.advance,getCurrent,selected,getCurrentTask,current,stage,store,entering,Exit.cleanup,
      Exit.robustCleanup,robust,privateMM,advanceCleanup,get,getThe,MonadStateOf.get,StateT.get,modifyKernel,setKernel,
      modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,pure,StateT.pure,
      StateT.run,Except.bind,Except.pure]

theorem cleanup_outcome {h s w tid task work answers} (inv : Invariant installed h s w) (stop : KernelStop h s)
    (mi : MachineInv s) (selected : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (stage : work.stage = .cleanup) :
    ∃ next, next.wait = work.wait ∧ next.childTidStore = none ∧ next.stage ≠ .notify ∧
      (advanceExit work).run ⟨s.external,answers,[],none,Engine.cpuInfo P⟩ =
        .ok (.exits,⟨advanceCleanup s.external tid next,answers,[],none,Engine.cpuInfo P⟩) := by
  let c : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  obtain ⟨robust,clear⟩ := stop.exitWork _ _ found
  have store := clear work (by simp [Task.exitWork,phase])
  obtain ⟨next,wait,empty,due,ran⟩ := cleanup_run (c := {c with failedGrowths := some []})
    selected found stage store robust (separate_mm inv mi found)
  exact ⟨next,wait,empty,due,VM.growingStacks_run_ok (Exit.advance work) c _ .exits ran⟩

theorem exit_cleanup_stop {h s w tid task work answers why} (inv : Invariant installed h s w) (stop : KernelStop h s)
    (mi : MachineInv s) (selected : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (failed : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  obtain ⟨next,_,_,_,ran⟩ := cleanup_outcome (answers := answers) inv stop mi selected found phase stage
  simp only [runOutcome,ran] at failed
  cases answers <;> cases failed
  exact .input _

private theorem cleanup_record {h s u d es tid task work next} (stop : KernelStop h s)
    (noStart : NoStarting s.external) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (external : u.external = advanceCleanup s.external tid next) (wait : next.wait = work.wait)
    (store : next.childTidStore = none) (due : next.stage ≠ .notify) :
    KernelStop (h ++ [⟨s,d,u,es⟩]) u := by
  let t := {task with phase := Task.Phase.exiting next}
  have here : u.external.task? tid = some t := by
    rw [external]; change (KernelData.modifyTask _ tid _).task? tid = _
    simp [task?_modifyTask,found,t]
  have other (id) (ne : id ≠ tid) : u.external.task? id = s.external.task? id := by
    rw [external]; change (KernelData.modifyTask _ tid _).task? id = _
    simp [task?_modifyTask,ne.symm]
  have init := Resources.initial stop noStart
  have sameHeld : t.heldWait = task.heldWait := by
    simp [t,Task.heldWait,Task.holdsResources,Task.exitWork,phase,stage,due,wait]
  have updated : Row s.external tid t := by
    refine ⟨fun w held => (init.rows tid task found).held _ (sameHeld ▸ held), (stop.exitWork _ _ found).1, ?_, ?_, ?_⟩
    · intro w exited; change some next = some w at exited; cases exited; exact store
    · intro ctx addr start; cases start
    · intro e w blocked; cases blocked
  have groups : u.external.processes = s.external.processes := external ▸ rfl
  have resources : Resources s.external u.external := by
    refine ⟨external ▸ rfl,external ▸ rfl,external ▸ rfl,external ▸ rfl,?_,?_⟩
    · intro id b row
      by_cases same : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row); exact updated
      · exact init.rows id b ((other id same).symm.trans row)
    · intro id b proc row group info queued
      have before : s.external.process? b.process = some proc := by simpa only [KernelData.process?,groups] using group
      by_cases same : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row); exact stop.signals _ _ _ found before info queued
      · exact stop.signals _ _ _ ((other id same).symm.trans row) before info queued
  apply resources.stop stop (fun _ => external ▸ rfl)
  · apply debug_of_saved
    · intro id b row
      by_cases same : id = tid
      · subst id; cases Option.some.inj (here.symm.trans row); trivial
      · exact saved_of_stop stop _ _ ((other id same).symm.trans row)
    · intro _ _ _ _ selected
      rw [external] at selected; cases selected
  · intro id b e row saved
    by_cases same : id = tid
    · subst id; cases Option.some.inj (here.symm.trans row); cases saved
    · have before := (other id same).symm.trans row
      exact issued_next (stop.issue _ _ _ before saved) _ ⟨b,before,saved⟩ ⟨b,row,saved⟩
  · intro id old new e w _ _ _ _ space _ _ args
    apply waitArgs_of_space (s := s) (u := u) _ (external ▸ rfl) args
    rw [space,external]; rfl

/-- Both cleanup substeps retain the exiting task's saved wait, the same
descriptions and signal records. Completion leaves the CPU unselected. -/
theorem exit_cleanup_step {h s w u tid task work answers r es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : KernelStop h s) (noStart : NoStarting s.external)
    (selected : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (stage : work.stage = .cleanup)
    (raw : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨next,wait,store,due,ran⟩ := cleanup_outcome (answers := answers) inv stop mi selected found phase stage
  simp only [runOutcome,ran] at raw
  cases answers <;> cases raw
  exact cleanup_record stop noStart found phase stage (KernelFrame.completed_exit rfl done_) wait store due

end ProvableZdr.Gate.Proof.Extra.KernelStop
