import ProvableZdr.Gate.Proof.EngineProjection.TransferSource

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserPrelude LinuxUserProofs.VM LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay Extra.KernelStop

private theorem readOp {k tab id sp} (d : DescriptorContext k tab) (buf n : BitVec 64)
    (access : ReadBuffer d buf.toNat n.toNat) (target : d.openFile.target = .pipe id) :
    FileOperations.read d sp buf n access = Pipe.read d.entry.openFileId d.openFile id buf n := by
  unfold FileOperations.read
  split <;> rename_i h <;> rw [target] at h <;> try contradiction
  cases h; rfl

private theorem scalarPipe {ctx : Context} {t e tid raw sp table id pipe}
    (d : DescriptorContext ctx.kernel table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table) (vm : ctx.kernel.currentSpace? = some sp)
    (cur : ctx.kernel.current = some tid) (row : ctx.kernel.currentTask? = some t)
    (phase : t.phase = .syscall e) (target : d.openFile.target = .pipe id)
    (live : ctx.kernel.pipe? id = some pipe) (blocking : d.openFile.hasFlag OpenFlags.O_NONBLOCK = false)
    (regions : ReadDestination.FileRegions sp) (scope : ctx.failedGrowths ≠ none) (no : VM.NoKvm ctx.kernel) :
    match (Read.execute (Read.Arguments.decode raw)).run ctx with
    | .error why => ReadStop ctx.kernel ctx why
    | .ok (out,last) => ReadResult tid t e out last.kernel := by
  have desc := VM.descriptorContext_run ctx.kernel table d.descriptor d.entry d.openFile ctx
    d.descriptorPresent d.openFilePresent
  simp only [Read.execute,Read.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,files,vm,StateT.run_pure,fd,desc]
  cases readable : d.openFile.readable? with
  | none =>
    simp only [checkRead,readable,pure_bind,StateT.run_pure]
    exact ⟨cur,no,row,rfl⟩
  | some witness =>
    simp only [checkRead,readable,transferSupport,target,OpenTarget.properties,pure_bind]
    by_cases user : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true
    · simp only [dite_eq_left user,StateT.run_pure,pure_bind,readOp _ _ _ _ target]
      exact ReadPipe.packet regions scope vm cur row phase live blocking no _ _ (Nat.min_le_right _ _)
    · simp only [dite_eq_right user,StateT.run_pure,pure_bind]
      exact ⟨cur,no,row,rfl⟩

/-- Every packet for a scalar read on the engine's stdin either rejects or completes safely,
including reads that extend the user stack or block on the input pipe. -/
theorem readStdinSafe {h s w run past solo loaded answers} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (image : EngineAt s run.tid)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (pending : s.external.pendingSyscall? run.tid = some call)
    (number : Engine.syscallNumber call.entry.context = Read.number)
    (stdin : (Engine.syscallArguments call.entry.context).arg1 = 0) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  have regions := ReadDestination.fileRegions_at_pending safe hist live source image call
  obtain ⟨cur,row,phase⟩ := pendingSyscall_lookup call
  have caller : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,cur,row]
  obtain ⟨site,blocking,queue⟩ := TransferSource.pipeSite src image call (by simp [stdin])
  obtain ⟨pipe,atPipe⟩ := Option.isSome_iff_exists.mp queue
  rw [transferPendingResult src call pending,number]
  change Quiet.SafeResult (match runOutcome s.external answers
      (withDriverReleaseOnReturn (growingStacks (Read.execute (Read.Arguments.decode raw)))) profileCpu with
    | .error why => Step.Result.ofStop (.syscall Read.number.toNat) why
    | .ok r => Engine.completeSyscall P s run.tid r)
  have done := readPacketSafe (ans := answers) (Read.execute (Read.Arguments.decode raw))
    src.machine.childCalls.rseq phase (pendingSignalQuiet inv src image call) (src.extra.prefixRest.noNotify _ _ row)
    (fun c grown scope => by
      obtain ⟨cur',row',tables,opens,pipes,no,sp,vm,regs⟩ := TransferSource.retry grown cur caller
        (pendingSpace image call) regions src.machine.pid1.noKvm
      let d : DescriptorContext c.kernel site.table := {site.descr with
        openFilePresent := by rw [opens]; exact site.descr.openFilePresent}
      exact scalarPipe d site.fd (tables.trans site.files) vm cur' row' phase site.pipe
        (by change c.kernel.pipes.get? site.id = _; rw [pipes]; exact atPipe) blocking regs scope no)
  rw [number] at done
  generalize hr : runOutcome s.external answers (withDriverReleaseOnReturn (growingStacks (Read.execute (Read.Arguments.decode raw)))) profileCpu = result at *
  cases result <;> exact done

end ProvableZdr.Gate.Proof.EngineProjectionCases
