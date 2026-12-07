import ProvableZdr.Gate.Proof.EngineProjection.WriteReplyStop

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.EngineReplay Extra.KernelStop

private theorem writevOp {k tab id sp} (d : DescriptorContext k tab) (v : BitVec 64) (n : BitVec 32)
    (access : WriteAccess d) (target : d.openFile.target = .pipe id) :
    FileOperations.writev d sp v n access = Pipe.vector d.entry.openFileId d.openFile id v n true := by
  unfold FileOperations.writev
  split <;> rename_i h <;> rw [target] at h <;> try contradiction
  cases h; rfl

private theorem vectorPipe {k raw tid t e} (a : PendingWriter k raw tid t e) (small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount) :
    ReadFile.Attempt k (WriteResult tid e) (Pipe.vector a.site.descr.entry.openFileId a.site.descr.openFile a.site.id
      raw.arg2 (raw.arg3.setWidth 32) true) := by
  unfold Pipe.vector
  apply VectorImport.afterImport (VectorImport.step a.row a.vm _ _ small (fun _ _ => a.backed.copy _ _ _))
  intro x good
  cases x with
  | failed err => exact a.ret _ good
  | empty => exact a.ret _ rfl
  | imported iter => exact a.pass iter.buffers iter.request good.1

theorem PendingWriter.vector {k raw tid t e} (a : PendingWriter k raw tid t e) (small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount) :
    ReadFile.Attempt k (WriteResult tid e) (Writev.execute (Writev.Arguments.decode raw)) := by
  intro c eq active
  subst k
  have desc := descriptorContext_run c.kernel a.site.table a.site.descr.descriptor a.site.descr.entry a.site.descr.openFile c
    a.site.descr.descriptorPresent a.site.descr.openFilePresent
  simp only [Writev.execute,Writev.Arguments.decode,getFileTable,getAddressSpace,StateT.run_bind,
    StateT.run_get,pure_bind,a.site.files,a.vm,StateT.run_pure,a.site.fd,desc]
  cases wr : a.site.descr.openFile.writable? with
  | none =>
    simp only [checkWriteVector,wr,pure_bind,StateT.run_pure]
    exact WriteResult.ret a.current a.row a.phase a.quiet a.refresh a.files.clean _ rfl
  | some witness =>
    simp only [checkWriteVector,wr,transferSupport,a.site.pipe,OpenTarget.properties,pure_bind,
      StateT.run_pure,writevOp _ _ _ _ a.site.pipe]
    have good := vectorPipe a small c rfl active
    generalize ran : (Pipe.vector a.site.descr.entry.openFileId a.site.descr.openFile a.site.id
      raw.arg2 (raw.arg3.setWidth 32) true).run c = result at *
    cases result <;> exact good

theorem writevSafe_of_backed {h s w tid answers} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (number : Engine.syscallNumber call.entry.context = Writev.number)
    (regions : ReadDestination.FileRegions (LinuxUserProofs.Memory.space s.external))
    (backed : BackedFileMappings s.external call.task.space) : Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  have args := (src.machine.childCalls.engine.pending tid image.1 call image.2).1.args
  rw [number] at args
  change (Llama2c.fdIn raw.arg1 [1,2] && decide (raw.arg3.toNat ≤ 2)) = true at args
  obtain ⟨fds,n⟩ := Bool.and_eq_true_iff.mp args
  have small : (raw.arg3.setWidth 32).toNat ≤ fastIovCount := by
    rw [BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_trans (of_decide_eq_true n) (by decide))
  exact writerReply inv src image call pending regions backed fds
    (Writev.execute (Writev.Arguments.decode raw)) (by rw [number]; rfl)
    (fun a => a.vector small)

end ProvableZdr.Gate.Proof.EngineProjectionCases
