import ProvableZdr.Gate.Proof.AttemptDrain

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- The descriptor facts needed at a pending or blocked PID-1 write. The
number names a descriptor in the caller's table. The wait holds an OFD. -/
structure WriteFdView (s : KernelState) (entry : SyscallEntry) (number : DescriptorNumber)
    (ofd : OpenFileId) (target : OpenTarget) : Prop where
  opened : ∃ file, s.external.openFiles.openFiles.get? ofd = some file ∧ file.target = target
  pending : ∀ task, s.external.task? pid1 = some task → task.phase = .syscall entry →
    descriptorId s pid1 number = some ofd
  blocked : ∀ task wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    wait.references.head? = some ofd

private theorem file_lookup (edge : Edge) (c : Call) :
    edge.callFile c = (callFileId edge c).bind edge.before.external.openFiles.openFiles.get? := by
  cases dec : edge.decision <;> simp [Edge.callFile,callFileId,dec,descriptorId,LinuxUserPrelude.descriptorFile?,Option.bind_assoc] <;> rfl

private theorem WriteFdView.resolve {edge : Edge} {c : Call} {entry number ofd target}
    (files : WriteFdView edge.before entry number ofd target) (actual : callFileId edge c = some ofd) :
    callFileId edge c = some ofd ∧ ∃ file, edge.callFile c = some file ∧ file.target = target := by
  obtain ⟨file,opened,kind⟩ := files.opened
  exact ⟨actual,file,by rw [file_lookup,actual]; exact opened,kind⟩

/-- A syscall reply uses the unsigned descriptor number in the caller's RDI. -/
theorem WriteFdView.reply {edge : Edge} {c : Call} {entry number ofd target task answers}
    (files : WriteFdView edge.before entry number ofd target) (dec : edge.decision = .reply answers)
    (found : edge.before.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (parent : c.tid = pid1) (arg : (c.args.arg1.setWidth 32).toNat = number) :
    callFileId edge c = some ofd ∧ ∃ file, edge.callFile c = some file ∧ file.target = target := by
  apply files.resolve
  simpa only [callFileId,dec,parent,arg] using files.pending task found phase

/-- A resumed write uses the open description retained by the blocked task. -/
theorem WriteFdView.resume {edge : Edge} (c : Call) {entry number ofd target task wait answers}
    (files : WriteFdView edge.before entry number ofd target) (dec : edge.decision = .resume pid1 answers)
    (found : edge.before.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    callFileId edge c = some ofd ∧ ∃ file, edge.callFile c = some file ∧ file.target = target := by
  apply files.resolve
  simpa [callFileId,dec,found,Task.heldWait,phase] using files.blocked task wait found phase

end ProvableZdr.Gate.Contracts.Reply
