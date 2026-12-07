import ProvableZdr.Gate.Proof.EngineProjection.ReadvAttempt
import ProvableZdr.Gate.Proof.EngineProjection.FirstWriteReader
import ProvableZdr.Gate.Proof.EngineProjection.FirstWriteClosed
import ProvableZdr.Gate.Proof.EngineProjection.TransferSource
import ProvableZdr.Gate.Proof.Machine.Extra.PipeChildGroup

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.EngineReplay Extra.KernelStop

/-- The actual output descriptor, caller and process group for one write attempt. -/
structure PendingWriter (k : KernelData) (raw : RawArguments) (tid : Tid) (t : Task) (entry : SyscallEntry) where
  site : PipeQuerySite k raw
  space : AddressSpace
  vm : k.currentSpace? = some space
  pipe : LinuxUser.Pipe
  live : k.pipe? site.id = some pipe
  blocking : site.descr.openFile.hasFlag OpenFlags.O_NONBLOCK = false
  files : PipeFiles site.descr.entry.openFileId k
  current : k.current = some tid
  task : k.task? tid = some t
  phase : t.phase = .syscall entry
  quiet : t.signalPending = false
  refresh : t.rseqNotify = false
  process : LinuxUser.Process
  group : k.process? t.process = some process
  child : t.process ≠ .namespaceInit
  peer : (k.threadsInOrder t.process).length ≠ k.tasks.size
  solo : k.threadsInOrder t.process = [(tid,t)]
  ready : ProvableZdr.Gate.Proof.Files.DeliveryReady k
  backed : BackedFileMappings k t.space
  /-- No read end of the pipe is outside the model (`InvariantExtra.pipesInside`), so the first
  pass never reaches the `O_DIRECT` packet gap. -/
  outside : pipe.externalReaders = 0

theorem PendingWriter.of_pending {h s w tid k} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (small : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ∈ [0,1,2])
    (regions : ReadDestination.FileRegions (LinuxUserProofs.Memory.space s.external))
    (backed : BackedFileMappings s.external call.task.space) (grown : KernelFrame.Grows s.external k) :
    Nonempty (PendingWriter k (Engine.syscallArguments call.entry.context) tid call.task call.entry) := by
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  have currentTask : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
  obtain ⟨site,blocking,queue⟩ := TransferSource.pipeSite src image call small
  obtain ⟨pipe,atPipe⟩ := Option.isSome_iff_exists.mp queue
  obtain ⟨current,_,tables,opens,pipes,no,sp,vm,_⟩ := TransferSource.retry grown cur currentTask
    (pendingSpace image call) regions src.machine.pid1.noKvm
  let d : DescriptorContext k site.table := {site.descr with
    openFilePresent := by rw [opens]; exact site.descr.openFilePresent}
  let site' : PipeQuerySite k (Engine.syscallArguments call.entry.context) :=
    ⟨site.table,tables.trans site.files,d,site.fd,site.id,site.pipe,site.opened⟩
  have rows := grown.quiet.tasks
  have now : k.task? tid = some call.task := by simpa only [KernelData.task?,rows] using row
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨p,group⟩ := (KernelFrame.task_resources facts.tasks row (by simp [Task.holdsResources,Task.exitWork,phase])).1
  have child : call.task.process ≠ .namespaceInit :=
    fun eq => image.1 (congrArg ProcessId.leaderTid ((facts.leaders tid call.task row).symm.trans eq))
  obtain ⟨init,found,parent,_⟩ := src.machine.pid1.pid1Process.task
  have initRow : k.task? pid1 = some init := by simpa only [KernelData.task?,rows] using found
  refine ⟨⟨site',sp,vm,pipe,?_,blocking,?_,current,now,phase,pendingSignalQuiet inv src image call,
    src.extra.prefixRest.noNotify _ _ row,p,?_,child,Procs.fatal_has_peer initRow parent child,
    Procs.ExitGroupCall.members (facts.leaders.of_tables rows) now,
    (Handled.of_quiet grown.quiet).ready (ProvableZdr.Gate.Proof.Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions),
    backed.growth grown, src.extra.pipesInside site.id pipe atPipe⟩⟩
  · change k.pipes.get? site.id = _; rw [pipes]; exact atPipe
  · refine ⟨⟨_,site.id,site'.descr.openFilePresent,site'.pipe⟩,?_,no⟩
    intro key op found ep target
    rw [opens] at found
    have usable := src.extra.stop.files _ _ found
    rw [target] at usable
    exact usable
  · simpa only [KernelData.process?,grown.quiet.processes] using group

theorem PendingWriter.row {k raw tid t e} (a : PendingWriter k raw tid t e) : k.currentTask? = some t := by
  simp [KernelData.currentTask?,a.current,a.task]

theorem PendingWriter.ret {k raw tid t e} (a : PendingWriter k raw tid t e) (v : BitVec 64)
    (normal : Errno.restartCode? v = none) : ReadFile.Attempt k (WriteResult tid e) (pure (.returns v)) := by
  intro c same _
  change WriteResult tid e (.returns v) c.kernel
  rw [same]
  exact .ret a.current a.row a.phase a.quiet a.refresh a.files.clean v normal

/-- Classify one first pass after either scalar dispatch or vector import. -/
theorem PendingWriter.pass {k raw tid t e} (a : PendingWriter k raw tid t e) (bs : List UserBuffer) (n : Nat)
    (bound : n ≤ maxRwCount) :
    ReadFile.Attempt k (WriteResult tid e)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
        a.site.descr.entry.openFileId a.site.descr.openFile a.site.id bs n 0 true) := by
  intro c same growth
  subst k
  cases reader : c.kernel.pipeHasReader a.site.id with
  | false =>
    have h := FirstWrite.closed (bs := bs) (n := n) (opened := a.site.descr.openFile) growth a.files a.live reader a.current a.task a.phase a.group
      a.child a.peer a.solo a.ready a.quiet a.refresh
    generalize ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      a.site.descr.entry.openFileId a.site.descr.openFile a.site.id bs n 0 true).run c = result at *
    cases result <;> exact h
  | true =>
    have h := FirstWrite.reader (bs := bs) growth a.files a.live reader a.blocking a.current a.row a.phase a.vm bound a.backed
      (.inl a.outside)
    cases ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      a.site.descr.entry.openFileId a.site.descr.openFile a.site.id bs n 0 true).run c with
    | error why => rw [ran] at h; exact h
    | ok pair => obtain ⟨out,last⟩ := pair; rw [ran] at h; exact .pipe h a.phase a.quiet a.refresh

end ProvableZdr.Gate.Proof.EngineProjectionCases
