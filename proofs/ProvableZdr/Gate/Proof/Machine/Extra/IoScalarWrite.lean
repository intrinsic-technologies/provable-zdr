import ProvableZdr.Gate.Proof.Machine.Extra.IoScalarRead
import ProvableZdr.Gate.Proof.Machine.Extra.ScalarPipeWait
import ProvableZdr.Gate.Proof.Sub.KfFields.SendFirstFile

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Contracts.Attempt Walk Transfers

variable {h} {s : KernelState} {w tid} {c : KernelData.PendingSyscall s.external tid}
    {a b : Context} {t : Task} {wait : Wait}

abbrev writeIter (raw : RawArguments) (file : OpenFileId) (opened : OpenFile) : SocketTransfer :=
  Stream.scalar file (Message.effectiveFlags opened 0) raw.arg2 (min raw.arg3.toNat maxRwCount)

/-- Only the pipe and VSOCK methods can park a scalar writer. The checked
buffer and the successful method run refer to the descriptor actually selected. -/
theorem writeMethods (site : BodyAt .write (h := h) (w := w) c a b t wait) :
    let raw := Engine.syscallArguments c.entry.context
    ∃ (table : FileTable) (d : DescriptorContext a.kernel table) (start : Context),
      a.kernel.currentFileTable? = some table ∧ d.descriptor = (raw.arg1.setWidth 32).toNat ∧ start.kernel = a.kernel ∧
      Nonempty (WriteBuffer d raw.arg2.toNat raw.arg3.toNat) ∧
      ((∃ p, d.openFile.target = .pipe p ∧
          (Pipe.write d.entry.openFileId d.openFile p raw.arg2 raw.arg3).run start = .ok (.blocked,b)) ∨
       (∃ sid, d.openFile.target = .socket sid ∧
          (Transfer.send (writeIter raw d.entry.openFileId d.openFile)).run start = .ok (.blocked,b))) := by
  let raw := Engine.syscallArguments c.entry.context
  have run : (Write.execute (.decode raw)).run a = .ok (.blocked,b) := site.run
  unfold Write.execute at run
  have tail := Transfers.run_get_bind run
  dsimp only at tail
  obtain ⟨table,sp,d,mid,tab,fd,same,checked⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ChildReadHandler ProvableZdr.Gate.Proof.ChildFds.read_front)
      tail (fun _ _ => BlockEntry.NeverBlocks.returns _)
  obtain ⟨access,start,test,method⟩ := run_bind_ok checked
  have kernel := (checkedWrite _ _ _ _ test).trans same
  cases access with
  | error _ => cases method
  | ok access =>
    refine ⟨table,d,start,tab,fd,kernel,⟨access⟩,?_⟩
    have targets := site.targets table d.descriptor d.entry d.openFile tab d.descriptorPresent d.openFilePresent
    change (FileOperations.write d sp raw.arg2 raw.arg3 access).run start = .ok (.blocked,b) at method
    unfold FileOperations.write at method
    split at method <;> first
      | (obtain ⟨_,bad⟩ := Contracts.Reply.regular_write_returns _ _ _ _ method; cases bad)
      | exact .inr ⟨_,by assumption,method⟩
      | exact (targets.1 _ (by assumption)).elim
      | exact (targets.2.1 _ (by assumption)).elim
      | exact (targets.2.2 _ (by assumption)).elim
      | exact .inl ⟨_,by assumption,method⟩
      | (cases method; done)
      | skip
    all_goals
      refine BlockEntry.NeverBlocks.elim ?_ method
      first | unfold DriverFile.transferGap | skip
      repeat' nonblocking_step

theorem writeClassifies : Classifies .write := by
  intro h s w tid c a b t wait site
  obtain ⟨_,d,start,tab,fd,same,_,methods⟩ := writeMethods site
  rcases methods with ⟨p,_,run⟩ | ⟨sid,_,run⟩
  · obtain ⟨addr,count,done,rfl⟩ := site.saved (scalar_pipe_write_formed _ _ _ _ _ run)
    exact .writePipe ..
  · have formed := (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SendFirstFile
        ProvableZdr.Gate.Proof.Sub.KfFields.ParentSession.transfer_first) _ (same ▸ site.vsocks) run
    obtain ⟨it,rfl,_⟩ := site.saved formed
    exact .writeSend ..

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation
