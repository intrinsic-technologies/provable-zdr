import ProvableZdr.Gate.Proof.EngineProjection.WriteSource

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.EngineReplay Extra.KernelStop

private theorem writeOp {k tab id sp} (d : DescriptorContext k tab) (buf n : BitVec 64)
    (access : WriteBuffer d buf.toNat n.toNat) (target : d.openFile.target = .pipe id) :
    FileOperations.write d sp buf n access = Pipe.write d.entry.openFileId d.openFile id buf n := by
  unfold FileOperations.write
  split <;> rename_i h <;> rw [target] at h <;> try contradiction
  cases h; rfl

theorem PendingWriter.scalar {k raw tid t e} (a : PendingWriter k raw tid t e) :
    ReadFile.Attempt k (WriteResult tid e) (Write.execute (Write.Arguments.decode raw)) := by
  intro c eq active
  subst k
  have desc := descriptorContext_run c.kernel a.site.table a.site.descr.descriptor a.site.descr.entry a.site.descr.openFile c
    a.site.descr.descriptorPresent a.site.descr.openFilePresent
  simp only [Write.execute,Write.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,a.site.files,a.vm,StateT.run_pure,a.site.fd,desc]
  cases wr : a.site.descr.openFile.writable? with
  | none =>
    simp only [checkWrite,wr,pure_bind,StateT.run_pure]
    exact WriteResult.ret a.current a.row a.phase a.quiet a.refresh a.files.clean _ rfl
  | some witness =>
    simp only [checkWrite,wr,transferSupport,a.site.pipe,OpenTarget.properties,pure_bind]
    by_cases user : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true
    · simp only [dite_eq_left user,StateT.run_pure,pure_bind,writeOp _ _ _ _ a.site.pipe,Pipe.write]
      by_cases zero : (min raw.arg3.toNat maxRwCount == 0) = true
      · simp only [zero,ite_true,StateT.run_pure]
        exact WriteResult.ret a.current a.row a.phase a.quiet a.refresh a.files.clean 0 rfl
      · simp only [zero,Bool.false_eq_true,ite_false]
        have good := a.pass [⟨raw.arg2.toNat,min raw.arg3.toNat maxRwCount⟩] _ (Nat.min_le_right raw.arg3.toNat maxRwCount) c rfl active
        generalize ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
          a.site.descr.entry.openFileId a.site.descr.openFile a.site.id [⟨raw.arg2.toNat,min raw.arg3.toNat maxRwCount⟩]
            (min raw.arg3.toNat maxRwCount) 0 true).run c = result at *
        cases result <;> exact good
    · simp only [dite_eq_right user,StateT.run_pure,pure_bind]
      exact WriteResult.ret a.current a.row a.phase a.quiet a.refresh a.files.clean _ rfl

/-- Both output syscalls select a live pipe. Rebuild its descriptor and process facts after each retry. -/
theorem writerReply {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (regions : ReadDestination.FileRegions (LinuxUserProofs.Memory.space s.external))
    (backed : BackedFileMappings s.external call.task.space)
    (fds : Llama2c.fdIn (Engine.syscallArguments call.entry.context).arg1 [1,2] = true)
    (op : SysM Outcome)
    (route : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) =
      runOutcome s.external answers (withDriverReleaseOnReturn (growingStacks op)) profileCpu)
    (attempt : ∀ {k}, PendingWriter k (Engine.syscallArguments call.entry.context) tid call.task call.entry →
      ReadFile.Attempt k (WriteResult tid call.entry) op) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  have small : ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat ∈ [0,1,2] := by
    simp [Llama2c.fdIn] at fds
    rcases fds with a | a <;> simp [a]
  rw [transferPendingResult src call pending,route]
  have done := writePacketSafe (tid := tid) (e := call.entry) (ans := answers) op src.machine.childCalls.rseq
    (fun c grown active => by
      obtain ⟨site⟩ := PendingWriter.of_pending inv src image call small regions backed grown
      have h := attempt site c rfl active
      generalize ran : op.run c = result at *
      cases result <;> exact h)
  generalize ran : runOutcome s.external answers (withDriverReleaseOnReturn (growingStacks op)) profileCpu = result at *
  cases result <;> exact done

theorem writeSafe_of_backed {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (number : Engine.syscallNumber call.entry.context = Write.number)
    (regions : ReadDestination.FileRegions (LinuxUserProofs.Memory.space s.external))
    (backed : BackedFileMappings s.external call.task.space) : Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  have args := (src.machine.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at args
  exact writerReply inv src image call pending regions backed args
    (Write.execute (Write.Arguments.decode (Engine.syscallArguments call.entry.context))) (by rw [number]; rfl) PendingWriter.scalar

end ProvableZdr.Gate.Proof.EngineProjectionCases
