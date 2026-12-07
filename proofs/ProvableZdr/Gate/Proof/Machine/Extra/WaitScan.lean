import ProvableZdr.Gate.Proof.CrossTask
import LinuxUserProofs.Process.WaitFrame
import LinuxUserProofs.VM.GrowingStacks

/-! The successful scans inside the wait4 evidence are shared by the stopped-result
proof and accepted-edge preservation. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- The kernel after recording the outcome of a wait4 scan without a reap. -/
def scanKernel (k : KernelData) (task : Task) (entry : SyscallEntry) (phase : Task.Phase) : KernelData :=
  let calling := {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}
  {calling.setTask pid1 {task with phase} with current := k.current}

/-- An empty child scan returns ECHILD without consuming the retry packet. -/
theorem empty_scan_run {k : KernelData} {task entry addr usage answers cpu target}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.child target addr usage))
    (off : k.current ≠ some pid1) (normal : answers.head? ≠ some .interrupt)
    (clean : VM.NoKvm k)
    (empty : let calling := {k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}
      ((match target with
        | .any => calling.processes.toList
        | .pid id => ((calling.process? id.toProcessId).map fun p => (id.toProcessId, p)).toList
        | .stalePid => []).filter (fun (p : ProcessId × LinuxUser.Process) => calling.parentProcess? p.2 == some task.process)) = []) :
    (resume pid1).run ⟨k,answers,[],none,cpu⟩ =
      .ok (0,⟨scanKernel k task entry (.parked (entry.complete Errno.ECHILD.result)),answers,[],none,cpu⟩) := by
  let caller := {task with phase := Task.Phase.syscall entry}
  let parked := {task with phase := Task.Phase.parked (entry.complete Errno.ECHILD.result)}
  let calling := {k with current := some pid1}.setTask pid1 caller
  let after := (k.setTask pid1 caller).setTask pid1 parked
  let initial : Context := ⟨k, answers, [], none, cpu⟩
  let before := {initial with failedGrowths := some []}
  let active := {before with kernel := calling}
  let last := {before with kernel := after}
  have callerRow : active.kernel.currentTask? = some caller := by
    change calling.task? pid1 = some caller
    simp [calling, task?_setTask]
  have scan := waitResumeNoChildren (c := active) target addr usage callerRow empty
  have ordinary : Errno.restartCode? Errno.ECHILD.result = none := rfl
  have step : (resumeStep pid1).run before = .ok (0, last) := by
    change (Wait4.resume target addr usage) ⟨calling, answers, [], some [], cpu⟩ = _ at scan
    simp [before, initial, last, resumeStep, found, blocked, off, waitOperations, normal,
      setKernel, readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
      setReleased_eq, KernelData.releaseOutputs_self, KernelData.releaseOutputs_of_sockets, List.foldlM_nil,
      List.filter_nil, readAnswer, set, MonadStateOf.set, StateT.set, setKernelAndEmit, Wait.releaseOrder, Wait.references,
      KernelData.releaseOpenFilesChecked, getCurrent, getCurrentTask, modifyCurrentTask,
      modifyKernel, get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.pure,
      StateT.run, Except.bind, Except.pure, pure,
      show ({k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) = calling from rfl,
      scan, active, ordinary, KernelData.currentTask?, calling, task?_setTask,
      caller, parked, after]
    <;> rfl
  have hit : last.kernel.task? pid1 = some parked := by
    change after.task? pid1 = _
    simp [after, task?_setTask]
  have clean' : VM.NoKvm after := ⟨clean.files, clean.vms⟩
  have driver : (Driver.releaseUnheld task.space).run last = .ok ((), last) :=
    VM.releaseUnheld_run_of_allKvmReferenced _ _ clean'.allKvmReferenced
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have wrapped : body.run before = .ok (0, last) := by
    unfold body withDriverReleaseOnCompletion
    have seen : before.kernel.task? pid1 = some task := found
    simp only [StateT.run_bind, StateT.run_get, pure_bind, seen, step]
    dsimp only [bind, Except.bind]
    simp only [hit, parked, Option.any_some, Bool.not_false, ite_true]
    change ((Driver.releaseUnheld task.space).run last >>= fun pair => .ok (0,pair.2)) = .ok (0,last)
    rw [driver]
    rfl
  have grown := VM.growingStacks_run_ok body initial last 0 wrapped
  exact grown

/-- Waiting on a matching live child restores the same blocked task and entry. -/
theorem live_scan_run {k : KernelData} {task entry child addr usage proc answers cpu}
    (found : k.task? pid1 = some task) (blocked : task.phase = .blocked entry (.child (.pid child) addr usage))
    (off : k.current ≠ some pid1) (quiet : task.signalPending = false)
    (group : k.process? child.toProcessId = some proc) (parent : proc.parentThread = some pid1)
    (live : proc.exitStatus = none) (normal : answers.head? ≠ some .interrupt) :
    (resume pid1).run ⟨k,answers,[],none,cpu⟩ =
      .ok (0,⟨scanKernel k task entry task.phase,answers,[],none,cpu⟩) := by
  let calling := ({k with current := some pid1}.setTask pid1 {task with phase := .syscall entry})
  let again := calling.setTask pid1 task
  let initial : Context := ⟨k, answers, [], none, cpu⟩
  let final : Context := ⟨{again with current := k.current}, answers, [], some [], cpu⟩
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have scan := TwoProcessFrame.wait_live calling pid1 child {task with phase := .syscall entry}
    entry proc addr usage rfl (by simp [calling, task?_setTask]) rfl group parent live answers cpu (some [])
  have restored : {task with phase := Task.Phase.blocked entry (.child (.pid child) addr usage)} = task := by
    rw [← blocked]
  change (Wait4.resume (.pid child) addr usage) ⟨calling, answers, [], some [], cpu⟩ = _ at scan
  rw [restored] at scan
  have active : again.currentTask? = some task := by
    change again.task? pid1 = _
    simp [again, task?_setTask]
  have retried : resumeStep pid1 {initial with failedGrowths := some []} = .ok (0, final) := by
    simp [initial, final, resumeStep, found, blocked, off, waitOperations, normal, setKernel,
      readIfNext, peekAnswer?, discard, Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply,
      setReleased_eq, KernelData.releaseOutputs_self, KernelData.releaseOutputs_of_sockets, List.foldlM_nil,
      List.filter_nil, readAnswer, set, MonadStateOf.set, StateT.set, getCurrentTask, quiet, setKernelAndEmit, Wait.releaseOrder,
      Wait.references, KernelData.releaseOpenFilesChecked, pure, StateT.pure, bind, StateT.bind,
      get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Except.bind, Except.pure,
      show ({k with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) = calling from rfl,
      scan, active, again]
  have finished : final.kernel.task? pid1 = some task := by
    change again.task? pid1 = _
    simp [again, task?_setTask]
  have wrapped : body.run {initial with failedGrowths := some []} = .ok (0, final) := by
    have row : ({initial with failedGrowths := some []} : Context).kernel.task? pid1 = some task := found
    simp [body, withDriverReleaseOnCompletion, row, retried, finished, blocked, StateT.run,
      bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.bind, Except.pure]
  have grown := VM.growingStacks_run_ok body initial final 0 wrapped
  exact grown

end ProvableZdr.Gate.Proof.Extra.KernelStop
