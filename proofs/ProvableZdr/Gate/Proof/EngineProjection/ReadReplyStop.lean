import ProvableZdr.Gate.Proof.EngineProjection.ReadFileSource
import ProvableZdr.Gate.Proof.EngineProjection.ReadRegularPacket
import ProvableZdr.Gate.Proof.EngineProjection.ReadStdin

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay VM

/-- Use the source projections to classify missing and dangling slots for the pending
engine call, including packets that supply extra answers after EBADF. -/
theorem missingTransferSafe {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (kind : FileDescriptorCall)
    (number : Engine.syscallNumber call.entry.context = kind.number)
    (absent : descriptorFile? s tid ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = none) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  obtain ⟨table,tbl⟩ := pendingTable src image call
  have files : s.external.currentFileTable? = some table := by
    simp [KernelData.currentFileTable?,KernelData.currentTask?,cur,row,tbl]
  have vm := pendingSpace image call
  have ran : Syscalls.execute s.external kind.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,s.external,[]⟩ else .error (.input .extra) := by
    cases slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat with
    | none => exact missing_descriptor_execute kind ⟨⟨table,files,slot⟩,fun _ => Option.isSome_of_eq_some vm⟩ src.machine.pid1.noKvm _ _
    | some entry =>
      apply (privconst% ProvableZdr.Gate.Proof.EngineProjection.DescriptorStops
        ProvableZdr.Gate.Proof.EngineProjectionCases.danglingPacket) kind files vm slot _ src.machine.pid1.noKvm
      simpa only [raw,descriptorFile?,row,tbl,Option.bind_eq_bind,Option.bind_some,slot] using absent
  rw [transferPendingResult src call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external kind.number raw answers profileCpu with
    | .error err => .ofStop (.syscall kind.number.toNat) err
    | .ok r => Engine.completeSyscall P s tid r)
  by_cases empty : answers = []
  · rw [ran,ite_eq_left empty]
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
      src.machine.childCalls.rseq
    exact ⟨rfl,call,pending,pendingSignalQuiet inv src image call,src.extra.prefixRest.noNotify _ _ row⟩
  · rw [ran,ite_eq_right empty]; trivial

/-- Every scalar read reply at a matched engine call is safe. The live archive supplies
the checkpoint length. The other possible file is the immutable launch tokenizer. -/
theorem readSafe {h s w run past solo loaded answers n} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (pending : s.external.pendingSyscall? run.tid = some call)
    (number : Engine.syscallNumber call.entry.context = Read.number) (eof : fileEndFacts s.external 7 = (false,some n)) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let fd := (raw.arg1.setWidth 32).toNat
  by_cases stdin : raw.arg1 = 0
  · exact readStdinSafe inv src image safe hist live source call pending number stdin
  cases visible : descriptorFile? s run.tid fd with
  | none => exact missingTransferSafe inv src image call pending .read number visible
  | some f =>
    have valid := (src.machine.childCalls.engine.pending run.tid image.1 call image.2).1.args
    rw [number] at valid
    change Llama2c.fdIn raw.arg1 [0,3,4] = true at valid
    have high : 3 ≤ fd := by
      simp [Llama2c.fdIn] at valid
      rcases valid with h | h | h <;> simp_all [fd]
    obtain ⟨table,file,size,pages,tbl,atFd,kind,fs,data⟩ := ReadFile.source inv src image call high visible eof
    have regions := ReadDestination.fileRegions_at_pending safe hist live source image call
    obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
    have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
    rw [transferPendingResult src call pending,number]
    change Quiet.SafeResult (match runOutcome s.external answers
        (withDriverReleaseOnReturn (growingStacks (Read.execute (Read.Arguments.decode raw)))) profileCpu with
      | .error why => Step.Result.ofStop (.syscall Read.number.toNat) why
      | .ok r => Engine.completeSyscall P s run.tid r)
    have done := readPacketSafe (ans := answers) (Read.execute (Read.Arguments.decode raw))
      src.machine.childCalls.rseq phase (pendingSignalQuiet inv src image call) (src.extra.prefixRest.noNotify _ _ row)
      (fun c grown scope => by
        obtain ⟨cur',row',tables,opens,_,no,sp,vm,regs⟩ := TransferSource.retry grown cur caller
          (pendingSpace image call) regions src.machine.pid1.noKvm
        have tree := grown.induct_state (A := fun k => k.fileSystem = s.external.fileSystem) rfl
          (by intro k id start n m _ old; unfold StackGrowth.grow; split <;> exact old)
        let now : FileContext c.kernel table := {file with
          openFilePresent := by rw [opens]; exact file.openFilePresent
          metadataPresent := by rw [tree]; exact file.metadataPresent}
        exact ReadFile.scalar now atFd.symm (tables.trans tbl) kind fs (by change c.kernel.fileSystem.contents.get? file.file = _; rwa [tree])
          vm cur' row' regs (ReadFile.retryAllocated src.machine image.1 call grown vm) scope no)
    rw [number] at done
    generalize hr : runOutcome s.external answers (withDriverReleaseOnReturn (growingStacks
      (Read.execute (Read.Arguments.decode raw)))) profileCpu = result at *
    cases result <;> exact done

end ProvableZdr.Gate.Proof.EngineProjectionCases
