import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.WriteParent
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ChildWriteSlot
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem writeStopped_of_handler
    (safe : HandlerAt 1 (fun raw => growingStacks (Files.Write.execute (.decode raw)))) :
    Stopped 1 :=
  stopped_of_handler rfl safe

theorem writeStopped : Stopped 1 := by
  apply writeStopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain ⟨cur,atTask,ph⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨_,⟨start,atStart⟩,⟨tab,atTable⟩,_⟩ := KernelFrame.task_resources facts.tasks atTask
    (by simp [Task.holdsResources,Task.exitWork,ph])
  let ctx : Context := {kernel := s.external,answers,cpu := Engine.cpuInfo P}
  let a := Files.Write.Arguments.decode (Engine.syscallArguments call.entry.context)
  change SafeHandlerResult ((growingStacks (Files.Write.execute a)).run ctx)
  apply growingSafe
  intro k xs growth
  let c : Context := {ctx with kernel := k, answers := xs, failedGrowths := some []}
  have caller := ReplyCopy.current_of_growth growth call
  have fields := CopyGrowth.kernel_after_growth growth
  have tabAt : k.currentFileTable? = some tab := by
    simp only [KernelData.currentFileTable?,caller,Option.bind_some]
    rw [fields]; exact atTable
  obtain ⟨sp,found⟩ := Option.isSome_iff_exists.mp ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
    ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space) growth (Option.isSome_iff_exists.mpr ⟨_,atStart⟩))
  have space : k.currentSpace? = some sp := by simpa only [KernelData.currentSpace?,caller,Option.bind_some] using found
  have safe : VM.NoKvm k := by rw [fields]; exact ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
  have active : c.failedGrowths ≠ none := by exact nofun
  apply scalarWriteAttempt (c := c) a caller safe tabAt space
  intro d number
  by_cases parent : tid = pid1
  · subst tid
    exact parentWriteMethod inv src growth cur atTask ph caller space tabAt d a.buffer a.count safe active
  have gate : childExecutable s tid ≠ some 4 := by
    intro engine
    unfold childExecutable at engine
    simp [engineTurn,actor,cur,parent,engine] at turn
  obtain ⟨id,slot⟩ := childWriteSlot inv src call parent gate nr
  have view := (Sub.ChildSetup.reporterWriteSource inv src call parent gate nr).1
  have free : IoFormation.FileFree call.task.space k :=
    growth.induct_state (A := IoFormation.FileFree call.task.space) view
      (fun _ _ _ _ _ upper old => old.grow upper)
  have fileRow := d.openFilePresent
  have kept := congrArg KernelData.openFiles fields
  change k.openFiles = s.external.openFiles at kept
  change k.openFiles.openFiles.get? d.entry.openFileId = some d.openFile at fileRow
  rw [kept] at fileRow
  have atFd : descriptorFile? s tid d.descriptor = some d.openFile := by
    rw [← kernelDescriptorFile?_eq]
    simp only [kernelDescriptorFile?,Option.bind_eq_some_iff]
    exact ⟨call.task,atTask,tab,atTable,d.entry,d.descriptorPresent,fileRow⟩
  rw [number] at atFd
  have eq := Option.some.inj (atFd.symm.trans slot)
  have kind : d.openFile.target = .pipe id := by rw [eq]; rfl
  have live := src.extra.stop.files _ _ fileRow
  rw [kind] at live
  obtain ⟨p,found⟩ := Option.isSome_iff_exists.mp live
  exact writePipeAttempt src growth cur atTask ph caller space d a.buffer a.count kind
    (by change k.pipe? id = some p; rw [fields]; exact found) (free.range .read) safe active

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
