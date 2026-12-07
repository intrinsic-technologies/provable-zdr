import ProvableZdr.Gate.Proof.EngineProjection.ReadvRegular
import ProvableZdr.Gate.Proof.EngineProjection.ReadReplyStop

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay VM

/-- Every readv packet, including a short scatter or a failed iovec import. The backing
hypothesis is used only to read the iovec array at the source and after stack growth. -/
theorem readvSafe_of_backed {h s w run past solo loaded answers n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (pending : s.external.pendingSyscall? run.tid = some call)
    (number : Engine.syscallNumber call.entry.context = Readv.number) (eof : fileEndFacts s.external 7 = (false,some n))
    (backed : BackedFileMappings s.external call.task.space) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let fd := (raw.arg1.setWidth 32).toNat
  have valid := (src.machine.childCalls.engine.pending run.tid image.1 call image.2).1.args
  rw [number] at valid
  change (Llama2c.fdIn raw.arg1 [0,3,4] && (raw.arg3 == 2)) = true at valid
  obtain ⟨fds,count⟩ := Bool.and_eq_true_iff.mp valid
  have small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount := by rw [beq_iff_eq.mp count]; decide
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
  have regions := ReadDestination.fileRegions_at_pending safe hist live source image call
  cases visible : descriptorFile? s run.tid fd with
  | none => exact missingTransferSafe inv src image call pending .readv number visible
  | some f =>
    rw [transferPendingResult src call pending,number]
    change Quiet.SafeResult (match runOutcome s.external answers
        (withDriverReleaseOnReturn (growingStacks (Readv.execute (Readv.Arguments.decode raw)))) profileCpu with
      | .error why => Step.Result.ofStop (.syscall Readv.number.toNat) why
      | .ok r => Engine.completeSyscall P s run.tid r)
    have done := readPacketSafe (ans := answers) (Readv.execute (Readv.Arguments.decode raw))
      src.machine.childCalls.rseq phase (pendingSignalQuiet inv src image call) (src.extra.prefixRest.noNotify _ _ row)
      (fun c grown scope => by
        obtain ⟨cur',row',tables,opens,pipes,no,sp,vm,regs⟩ := TransferSource.retry grown cur caller
          (pendingSpace image call) regions src.machine.pid1.noKvm
        have copies := backed.arrayCopies grown raw.arg2 (raw.arg3.setWidth 32).toNat
        by_cases stdin : raw.arg1 = 0
        · obtain ⟨site,blocking,queue⟩ := TransferSource.pipeSite src image call
            (by change fd ∈ _; simp [fd,stdin])
          obtain ⟨pipe,atPipe⟩ := Option.isSome_iff_exists.mp queue
          let d : DescriptorContext c.kernel site.table := {site.descr with
            openFilePresent := by rw [opens]; exact site.descr.openFilePresent}
          exact readvPipe d site.fd (tables.trans site.files) vm cur' row' phase site.pipe
            (by change c.kernel.pipes.get? site.id = _; rw [pipes]; exact atPipe) blocking regs scope no small copies
        · have high : 3 ≤ fd := by
            simp [Llama2c.fdIn] at fds
            rcases fds with h | h | h <;> simp_all [fd]
          obtain ⟨table,file,size,pages,tbl,atFd,kind,fs,data⟩ := ReadFile.source inv src image call high visible eof
          have tree := grown.induct_state (A := fun k => k.fileSystem = s.external.fileSystem) rfl
            (by intro k id start n m _ old; unfold StackGrowth.grow; split <;> exact old)
          let now : FileContext c.kernel table := {file with
            openFilePresent := by rw [opens]; exact file.openFilePresent
            metadataPresent := by rw [tree]; exact file.metadataPresent}
          exact ReadFile.vector now atFd.symm (tables.trans tbl) kind fs
            (by change c.kernel.fileSystem.contents.get? file.file = _; rwa [tree])
            vm cur' row' regs (ReadFile.retryAllocated src.machine image.1 call grown vm) scope no small copies)
    rw [number] at done
    generalize hr : runOutcome s.external answers (withDriverReleaseOnReturn (growingStacks
      (Readv.execute (Readv.Arguments.decode raw)))) profileCpu = result at *
    cases result <;> exact done

end ProvableZdr.Gate.Proof.EngineProjectionCases
