import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseProgress
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors
import ProvableZdr.Gate.Proof.Machine.Extra.RunCopies
import ProvableZdr.Gate.Proof.Machine.Quiet.StepSafe
import ProvableZdr.Gate.Proof.Machine.Extra.Network
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitSource

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

private theorem consume_current (k : KernelData) (id : OpenFileId) :
    (k.consumeEventfdCounter id).2.current = k.current := by
  unfold KernelData.consumeEventfdCounter
  repeat first | rfl | split

private theorem releaseKvmVmIrqfds_current (k : KernelData) (vm : KvmVmId) :
    (k.releaseKvmVmIrqfds vm).current = k.current := by
  unfold KernelData.releaseKvmVmIrqfds
  split
  · rfl
  · apply List.foldlRecOn (motive := fun u : KernelData => u.current = k.current) _ _ rfl
    intro u before reg _
    dsimp only
    split <;> exact (consume_current u reg.openFileId).trans before

private theorem releaseDriverFile_current (k : KernelData) (file : OpenFileId) :
    (k.releaseDriverFile file).current = k.current := by
  unfold KernelData.releaseDriverFile
  repeat' first | rfl | exact releaseKvmVmIrqfds_current k _ | split

private theorem releaseDriverReferences_current (k : KernelData) (file : OpenFileId) :
    (k.releaseDriverReferences file).current = k.current := by
  have irq (s : KernelData) : (s.releaseEventfdIrqfd file).current = s.current := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := fun u : KernelData => u.current = s.current) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  have io (s : KernelData) : (s.releaseEventfdIoeventfds file).current = s.current := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := fun u : KernelData => u.current = s.current) _ _ rfl
    rintro _ prior ⟨_,_⟩ _; exact prior
  unfold KernelData.releaseDriverReferences
  repeat' first | rfl | exact (io _).trans (irq _) | split

/-- Releasing an open description never selects a task (driver state included). -/
private theorem releaseOpenFile_current (s : KernelData) (file : OpenFileId) :
    (s.releaseOpenFile file).current = s.current := by
  have base : ((s.releaseDriverFile file).releaseDriverReferences file).current = s.current :=
    (releaseDriverReferences_current _ file).trans (releaseDriverFile_current s file)
  have resources : (VM.releasedFileResources s file).current = s.current := by
    unfold VM.releasedFileResources
    dsimp only
    repeat' split
    all_goals
      dsimp only [KernelData.dropUnopenedPipes,KernelData.notifyPipeReaders,KernelData.notifyPipeWriters]
      exact base
  rw [KernelData.releaseOpenFile_eq]
  split
  · rfl
  · split <;> exact resources

/-- Resource release cannot select a task. This uses the kernel release fold
directly so it also applies inside the source-facts induction. -/
private theorem releaseCurrent {k u : KernelData} {task es} (_net : OnlyVsockSockets k)
    (released : k.releaseDepartedE [task] = .ok (u,es)) : u.current = k.current := by
  obtain ⟨ran,-⟩ := KernelData.releaseDepartedE_ok released
  refine KernelData.releaseDeparted_one_rec (fun v => v.current = k.current) rfl ?_ ?_ ?_ ?_ ran
  · intro v sp ft fs keep _ _ _; exact keep
  · intro v fd keep; exact (releaseOpenFile_current v fd).trans keep
  · intro v t keep; exact keep
  · intro v pages keep; exact keep

/-- The `KernelStop` latches enable an empty release reply before any network
update. This probes the old paid ledger even when the next actual decision is different. -/
theorem releaseProbe {h j tid task work} (mi : MachineInv j) (stop : KernelStop h j) (selected : j.external.current = some tid)
    (row : j.external.task? tid = some task) (ph : task.phase = .exiting work) (stage : work.stage = .release) :
    ∃ u es, Engine.step P j (.reply []) = .next u es := by
  let base := finishExitStage j.external tid work .notify
  have tables : KernelStop.ReleaseTables base :=
    ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩⟩
  obtain ⟨next,events,released⟩ := KernelStop.departed_progress tables
  have kept := KernelStop.release_departed_files tables released
  have idle : next.current = none := releaseCurrent tables.protocols released
  obtain ⟨plain,-⟩ := KernelData.releaseDepartedE_ok released
  have found : next.task? tid = some {task with phase := .exiting {work with stage := .notify}} := by
    rw [KernelData.task?,kept.tasks]
    change (finishExitStage j.external tid work .notify).task? tid = _
    simp [finishExitStage_task,row]
  exact ⟨_,_,engine_exit_release j selected row ph stage plain (Syscalls.setReleased_run _ _) idle
    (by simp [found,Task.exitWork]) (Quiet.areasKept_of_source mi.childCalls.rseq next)⟩

private theorem pipeOfView {j u : KernelState} {id file sink} (view : engineSocketView u = engineSocketView j)
    (found : j.external.openFiles.openFiles.get? id = some file) (target : file.target = .pipe sink) :
    u.external.openFiles.openFiles.get? id = some file := by
  let mask := fun (f : OpenFile) => match f.target.testEpoll with
    | .is _ => {f with target := .epoll {}} | .isNot | .unknown => f
  have project := congrArg (fun v : EngineSocketView => v.file id) view
  change (u.external.openFiles.openFiles.get? id).map mask = (j.external.openFiles.openFiles.get? id).map mask at project
  have keep : mask file = file := by simp [mask,target,OpenTarget.testEpoll]
  rw [found,Option.map_some,keep] at project
  obtain ⟨opened,atFile,same⟩ := Option.map_eq_some_iff.mp project
  have kind := congrArg OpenFile.target same
  rw [target] at kind
  cases t : opened.target <;> simp [mask,t,OpenTarget.testEpoll] at kind same <;> exact atFile.trans (congrArg some same)

/-- The output reader and every descriptor which could become a socket can be
looked up in the socket-erased machine. Exit marking changes only the task table and selection. -/
theorem releaseFilesOfNetwork {j u : KernelState} {id event log tid task work table reader file sink}
    (old : ChildReleaseFiles (finishExitStage j.external tid work .notify) task table reader file sink)
    (step : Engine.step P j (.network id event) = .next u log) :
    ChildReleaseFiles (finishExitStage u.external tid work .notify) task table reader file sink := by
  have view := network_view step
  have tasks := (network_child_tables step).1
  have marked : (finishExitStage u.external tid work .notify).tasks = (finishExitStage j.external tid work .notify).tasks :=
    congrArg (fun ts : Std.TreeMap Tid Task compare => ts.modify tid (fun t => {t with phase := .exiting {work with stage := .notify}})) tasks
  have tables : u.external.fileTables = j.external.fileTables :=
    congrArg (fun v : EngineSocketView => v.machine.external.fileTables) view
  have oldKvm : NoKvm j.external := ⟨old.noKvm.files,old.noKvm.vms⟩
  have free := network_noKvm oldKvm view
  refine ⟨⟨free.files,free.vms⟩,pipeOfView view old.found old.endPoint,old.endPoint,
    marked ▸ old.peer,marked ▸ old.privateTable,old.wait,?_,old.separate,?_⟩
  · change u.external.fileTables.get? task.fileTable = some table
    rw [tables]
    exact old.tableFound
  · intro p member opened hit sid target
    exact old.plain p member opened (network_socket_file view.symm target hit) sid target

end ProvableZdr.Gate.Proof.Extra.EngineReplay
