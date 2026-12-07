import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Llama2c.Img.Image
import LinuxUserProofs.VM.StoreFaultThread
import LinuxUserProofs.VM.CallSteps

namespace ProvableZdr.Llama2c.MapWeights.FaultExit
open X86 X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

def observed (k : KernelData) := (k.fileSystem, k.backing, k.pipes, k.ttys, k.openFiles)
theorem observedCount {a b : KernelData} (same : observed a = observed b) : armedCount a = armedCount b := by
  have files : a.openFiles = b.openFiles := congrArg (fun v => v.2.2.2.2) same
  simp only [armedCount,armedTimers,files]

private def stageData (k : KernelData) := (observed k, k.spaces, k.fileTables, k.openFiles, k.sockets)

private abbrev queuedTask (task : Task) (proc : LinuxUser.Process) (s : ExitStep) : Task :=
  {task with phase := .exiting (stagedWork proc (.killed Signal.SIGSEGV true) s), pendingSignals := [], rseq := none, rseqNotify := false}

private theorem stagedTask {k : KernelData} {tid task proc addr} (stage : ExitStep)
    (initial : StagedKillAlone k tid task proc) (user : task.phase = .user) :
    (killedKernel (pushTrappedAt k tid task addr) tid task proc stage).task? tid =
      some (queuedTask task proc stage) := by
  let base := pushTrappedAt k tid task addr
  let trapped := {task with phase := .trapped (pushTrapAt addr)}
  have found : base.task? tid = some trapped := by
    simp only [base,pushTrappedAt,task?_setTask,ite_true,trapped]
  have entered := (trappedGroup_tables (task:=trapped) found (toList_setTask_alone initial.alone)
    initial.group (trap:=pushTrapAt addr) rfl (.killed Signal.SIGSEGV true)).1
  rw [show startGroupExit base tid trapped proc (.killed Signal.SIGSEGV true) =
      startGroupExit base tid task proc (.killed Signal.SIGSEGV true) from startGroupExit_user_trapped _ _ _ _ _ _ user] at entered
  let atStage (s : ExitStep) := (killedKernel base tid task proc s).task? tid = some (queuedTask task proc s)
  have next {s t : ExitStep} (edge : nextExitStep s = some t) (src : atStage s) : atStage t := by
    unfold atStage killedKernel at *
    rw [← stagedKernel_next edge]
    change (({stagedKernel base tid task proc _ s with current := some tid} : KernelData).modifyTask tid _).task? tid = _
    rw [task?_modifyTask,ite_eq_left rfl]
    change ((stagedKernel base tid task proc _ s).task? tid).map _ = _
    rw [src]
    rfl
  have start : atStage .enter := entered
  have cleanup := next (s:=.enter) rfl start
  have release := next (s:=.stage .cleanup) rfl cleanup
  have notify := next (s:=.stage .release) rfl release
  rcases stage with _ | (_ | _ | _) <;> assumption

private theorem startData {k : KernelData} {tid : Tid} {task : Task} {proc addr}
    (user : task.phase = .user) (quiet : task.signalPending = false) :
    stageData (killedKernel (pushTrappedAt k tid task addr) tid task proc .enter) = stageData k := by
  have noRetarget (u : KernelData) : u.retargetSignals tid task (~~~task.blockedSignals) = u := by
    simp [KernelData.retargetSignals,quiet]
  simp only [killedKernel,stagedKernel,startGroupExit,startGroupExitMembers,List.foldl_cons,List.foldl_nil,
    Syscalls.Exit.beginThread,Task.exitWork,user,noRetarget,Option.isSome_none,Bool.false_eq_true,
    ite_false,Task.heldWait,Id.run,pure]
  split <;> rfl

theorem observedAtStart {k : KernelData} {tid : Tid} {task : Task} {proc addr}
    (user : task.phase = .user) (quiet : task.signalPending = false) :
    observed (killedKernel (pushTrappedAt k tid task addr) tid task proc .enter) = observed k :=
  congrArg Prod.fst (startData user quiet)

private theorem safeAfterTimers {l : Launch} {s : KernelState} {k u : KernelData}
    (h : TimersExpired k u) (safe : Safe l.initial {s with external := k} l.tid l.ports) :
    Safe l.initial {s with external := u} l.tid l.ports := by
  induction h generalizing s with
  | refl => exact safe
  | expire tm found target armed tail ih =>
    exact ih (s:=s) (Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry _ tm safe found target)

/-- Cleanup after a default SIGSEGV preserves the launch observations at every
    stage, with the selected task scheduled or idle and with intervening expiries. -/
theorem stagedSafe {l : Launch} {s : KernelState} {task proc addr stage} {x : State Img.image}
    (safe : Safe l.initial s l.tid l.ports) (initial : StagedKillAlone s.external l.tid task proc)
    (user : task.phase = .user) (quiet : task.signalPending = false)
    (h : KilledFrom x (pushTrappedAt s.external l.tid task addr) l.tid task proc stage) :
    Safe l.initial x.machine l.tid l.ports := by
  let k := killedKernel (pushTrappedAt s.external l.tid task addr) l.tid task proc stage
  have frame : stageData k = stageData s.external := by
    rcases stage with _ | (_ | _ | _) <;> exact startData user quiet
  have selected := stagedTask (addr:=addr) stage initial user
  have transfer {u : KernelData} (history : TimersExpired u x.machine.external)
      (data : stageData u = stageData k) (taskAt : u.tasks = k.tasks) :
      Safe l.initial x.machine l.tid l.ports := by
    apply safeAfterTimers (s:=x.machine) history
    have view := data.trans frame
    simp only [stageData,observed,Prod.mk.injEq] at view
    obtain ⟨⟨fs,backing,pipes,ttys,_⟩,spaces,tables,files,_⟩ := view
    have hit : u.task? l.tid = some (queuedTask task proc stage) := by
      unfold KernelData.task?; rw [taskAt]; exact selected
    have tasks : x.machine.external.tasks = u.tasks := history.memory.2.2.2
    refine ⟨?_,⟨fs.trans safe.files.1,?_⟩,?_,?_,?_,?_⟩
    · intro id t found
      by_cases eq : id = l.tid
      · subst id
        cases Option.some.inj (found.symm.trans hit)
        refine ⟨(safe.completions _ _ initial.found).1,?_,?_⟩ <;> intro _ _ bad <;> cases bad
      · have gone := h.staged.kernel.gone eq
        unfold KernelData.task? at gone
        rw [tasks] at gone
        change u.tasks.get? id = some t at found
        rw [gone] at found
        contradiction
    · intro pg hp off hi
      rw [backing]; exact safe.files.2 pg hp off hi
    · intro fd f desc
      apply safe.opened fd f
      simpa only [descriptorFile?,hit,initial.found,KernelData.fileTable?,tables,files,Option.bind_eq_bind,
        Option.bind_some] using desc
    · intro t sp found space
      cases Option.some.inj (found.symm.trans hit)
      exact safe.mapped task sp initial.found (by simpa only [KernelData.space?,spaces] using space)
    · intro id; simpa only [ttyWritten,KernelData.tty?,ttys] using safe.ttys id
    · simpa only [pipeBytes,KernelData.pipe?,pipes] using safe.bounded
  rcases h.kernel with hist | hist <;> exact transfer hist rfl rfl

theorem retireData (k : KernelData) (tid : Tid) (pid : ProcessId) :
    observed (retireExitTask k tid pid) = observed k ∧ (retireExitTask k tid pid).tasks = k.tasks.erase tid := by
  let view (u : KernelData) := (observed u,u.tasks)
  have signal : view (k.retireSignalTarget pid tid) = view k := by
    unfold KernelData.retireSignalTarget
    split <;> rfl
  have leader (u : KernelData) : view (u.rememberLeader pid) = view u := by
    unfold KernelData.rememberLeader
    simp only [Id.run]; split <;> rfl
  simp only [view,Prod.mk.injEq] at signal leader
  unfold retireExitTask
  split
  · exact ⟨(leader _).1.trans signal.1,congrArg (·.erase tid) ((leader _).2.trans signal.2)⟩
  · exact ⟨signal.1,congrArg (·.erase tid) signal.2⟩

theorem safeOfGone {l : Launch} {s t : KernelState}
    (old : Safe l.initial s l.tid l.ports) (frame : observed t.external = observed s.external)
    (gone : ∀ id, t.external.task? id = none) : Safe l.initial t l.tid l.ports := by
  simp only [observed,Prod.mk.injEq] at frame
  obtain ⟨fs,backing,pipes,ttys,_⟩ := frame
  refine ⟨?_,⟨fs.trans old.files.1,?_⟩,?_,?_,?_,?_⟩
  · intro id task hit; rw [gone] at hit; contradiction
  · intro pg hp off hi; rw [backing]; exact old.files.2 pg hp off hi
  · intro fd f hit; simp [descriptorFile?,gone] at hit
  · intro task space hit _; rw [gone] at hit; contradiction
  · intro id; simpa only [ttyWritten,KernelData.tty?,ttys] using old.ttys id
  · simpa only [pipeBytes,KernelData.pipe?,pipes] using old.bounded

/-- The exact store published by notify retires the sole task and preserves
    the file contents, terminal observations and pipe queues of the live stage. -/
theorem safeAfterNotify {l : Launch} {s t : KernelState} {pid status}
    (old : Safe l.initial s l.tid l.ports) (only : ∀ id, id ≠ l.tid → s.external.task? id = none)
    (terminal : t.external = finishLoneExit (retireExitTask s.external l.tid pid) pid status status) :
    Safe l.initial t l.tid l.ports := by
  obtain ⟨frame,tasks⟩ := retireData s.external l.tid pid
  apply safeOfGone old
  · rw [terminal]; exact frame
  · intro id
    rw [terminal]
    change (retireExitTask s.external l.tid pid).tasks.get? id = none
    rw [tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
    split
    · rfl
    · rename_i ne
      exact only id (fun same => ne (by rw [same]; simp))

/-- The store published by notify has no tasks left. -/
theorem goneAfterNotify {s t : KernelState} {tid pid status}
    (only : ∀ id, id ≠ tid → s.external.task? id = none)
    (terminal : t.external = finishLoneExit (retireExitTask s.external tid pid) pid status status) :
    ∀ id, t.external.task? id = none := by
  obtain ⟨_,tasks⟩ := retireData s.external tid pid
  intro id
  rw [terminal]
  change (retireExitTask s.external tid pid).tasks.get? id = none
  rw [tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
  split
  · rfl
  · rename_i ne
    exact only id (fun same => ne (by rw [same]; simp))

/-- A timer can change several open-file descriptions during fatal cleanup,
    while the socket namespace remains the original namespace. -/
theorem sockets {l : Launch} {s : KernelState} {task proc addr stage} {x : State Img.image}
    (user : task.phase = .user) (quiet : task.signalPending = false)
    (h : KilledFrom x (pushTrappedAt s.external l.tid task addr) l.tid task proc stage) :
    x.machine.external.sockets = s.external.sockets := by
  let k := killedKernel (pushTrappedAt s.external l.tid task addr) l.tid task proc stage
  have data : stageData k = stageData s.external := by
    rcases stage with _ | (_ | _ | _) <;> exact startData user quiet
  have kept {a b : KernelData} (hist : TimersExpired a b) : b.sockets = a.sockets := by
    induction hist with | refl => rfl | expire _ _ _ _ _ ih => exact ih
  have socketsAt : k.sockets = s.external.sockets :=
    congrArg (fun v => v.2.2.2.2) data
  rcases h.kernel with hist | hist <;> exact (kept hist).trans socketsAt

end ProvableZdr.Llama2c.MapWeights.FaultExit
