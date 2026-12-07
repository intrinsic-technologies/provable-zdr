import ProvableZdr.Gate.Proof.Machine.Fields.MasksTransfer
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplyFile
import ProvableZdr.Gate.Proof.Machine.Fields.MasksReplySimple

namespace ProvableZdr.Gate.Proof.MaskSteps
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk Transfers
open LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket

namespace Safe
private theorem firstSend (it : SocketTransfer) : Safe (Vsock.send it) := send it

private theorem firstPipe (f opened id addr count) : Safe (Pipe.write f opened id addr count) := by
  unfold Pipe.write
  repeat' first | with_reducible apply writePass | mask_walk

private theorem pipeVector (f opened id addr count) : Safe (Pipe.vector f opened id addr count true) := by
  unfold Pipe.vector
  simp only [ite_true]
  repeat' first
    | with_reducible apply writePass
    | with_reducible apply read (Reads.importIovecs ..)
    | mask_walk
end Safe

namespace IO
private theorem socketReceive (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : ReadyRows c.kernel)
    (ran : (Transfer.receive it addressed).run c = .ok (out,l)) : Rows l.kernel := by
  unfold Transfer.receive at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Safe _ from (act m tail).1
  repeat' first | with_reducible apply Safe.receive | with_reducible apply Safe.read (Reads.errors _) | mask_walk

private theorem socketSend (it : SocketTransfer) (addressed : Bool) {c l : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : ReadyRows c.kernel)
    (ran : (Transfer.send it addressed).run c = .ok (out,l)) : Rows l.kernel := by
  unfold Transfer.send at ran
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := run_bind_ok ran
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Safe _ from (act m tail).1
  repeat' first | with_reducible apply Safe.firstSend | with_reducible apply Safe.read (Reads.errors _) | mask_walk

private theorem socketVector (f flags addr count writing) {c last : Context} {out}
    (sockets : OnlyVsockSockets c.kernel) (m : ReadyRows c.kernel)
    (ran : (Transfer.vector f flags addr count writing).run c = .ok (out,last)) : Rows last.kernel := by
  unfold Transfer.vector at ran
  obtain ⟨i,mid,look,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ look
  have ms : ReadyRows mid.kernel := same ▸ m
  have ss : OnlyVsockSockets mid.kernel := same ▸ sockets
  cases i with
  | failed | empty => cases tail; exact ms.1
  | imported iovecs =>
    dsimp only at tail
    try simp only [pure_bind] at tail
    split at tail
    · exact socketSend _ _ ss ms tail
    · exact socketReceive _ _ ss ms tail

private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : Masked (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _
private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : Masked (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem readTarget {k : KernelData} {table : FileTable} (saved : Rows k) (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 64) (access : ReadBuffer d buf.toNat count.toNat) 
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : ReadyRows ctx.kernel)
    (ran : (FileOperations.read d space buf count access).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold FileOperations.read at ran
  split at ran <;> first
    | exact Regular.read saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact m.1.setter (SetterFrame.PipeIO.read _ _ _ _ _ ran)
    
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Masked _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Masked.read (Reads.importIovecs ..)
      | mask_walk
  · split at ran
    · cases ran; exact m.1
    · exact socketReceive _ _ sockets m ran

private theorem writeTarget {k : KernelData} {table : FileTable} (saved : Rows k) (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 64) (access : WriteBuffer d buf.toNat count.toNat) 
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : ReadyRows ctx.kernel)
    (ran : (FileOperations.write d space buf count access).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold FileOperations.write at ran
  split at ran <;> first
    | exact Regular.write saved d space buf count m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | exact (Safe.firstPipe _ _ _ _ _ m ran).1
    | exact socketSend _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Masked _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Masked.read (Reads.importIovecs ..)
      | mask_walk

private theorem readvTarget {k : KernelData} {table : FileTable} (saved : Rows k) (d : DescriptorContext k table) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32) 
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : ReadyRows ctx.kernel)
    (ran : (FileOperations.readv d space buf count).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold FileOperations.readv at ran
  split at ran <;> first
    | exact Regular.mapped _ (Regular.readv saved d space buf count) m.1 ran
    
    
    | exact m.1.setter (SetterFrame.PipeIO.read_vector _ _ _ _ _ ran)
    | exact socketVector _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Masked _ from act m.1 ran
    repeat' first
      | with_reducible apply driverRead (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Masked.read (Reads.importIovecs ..)
      | mask_walk

private theorem writevTarget {k : KernelData} {table : FileTable} (saved : Rows k) (d : DescriptorContext k table) (plain : TransferTarget d.openFile.target) (space : AddressSpace) (buf : BitVec 64) (count : BitVec 32) (access : WriteAccess d) 
    {ctx last : Context} {out} (sockets : OnlyVsockSockets ctx.kernel) (m : ReadyRows ctx.kernel)
    (ran : (FileOperations.writev d space buf count access).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold FileOperations.writev at ran
  split at ran <;> first
    | exact Regular.mapped _ (Regular.writev saved d space buf count) m.1 ran
    | exact (plain.1 _ (by assumption)).elim
    
    | exact (Safe.pipeVector _ _ _ _ _ m ran).1
    | exact socketVector _ _ _ _ _ sockets m ran
    | (cases ran; done)
    | skip
  · unfold DriverFile.transferGap at ran
    suffices act : Masked _ from act m.1 ran
    repeat' first
      | with_reducible apply driverWrite (by assumption)
      | with_reducible apply Regular.mapped
      | with_reducible apply Masked.read (Reads.importIovecs ..)
      | mask_walk

private abbrev Inputs (k : KernelData) := ReadyRows k ∧ OnlyVsockSockets k ∧ CallerTargets k

private theorem grow {k : KernelData} (h : Inputs k) (id addr count perm kind) :
    Inputs (StackGrowth.grow k id addr count perm kind) := by
  have q := Quiet.grow k id addr count perm kind
  refine ⟨⟨h.1.1.tables q.tasks q.processes,(Handled.of_quiet q).ready h.1.2⟩,?_,h.2.2.grow id addr count perm kind⟩
  unfold StackGrowth.grow
  split <;> exact h.2.1
private theorem readBody (args : Read.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold Read.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedRead _ _ _ _ check
    have p : Inputs c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact readTarget h.1.1 d plain space _ _ _ p.2.1 p.1 r
private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold Write.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWrite _ _ _ _ check
    have p : Inputs c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact writeTarget h.1.1 d plain space _ _ _ p.2.1 p.1 r
private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold Readv.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedReadVector _ _ check
    have p : Inputs c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact readvTarget h.1.1 d space _ _ p.2.1 p.1 r
private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out} (h : Inputs ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out,last)) : Rows last.kernel := by
  unfold Writev.execute at ran
  have tail := run_get_bind ran
  dsimp only at tail
  obtain ⟨table, space, d, mid, found, same, tail⟩ := front tail
  have prior : Inputs mid.kernel := same ▸ h
  cases d with
  | none => cases tail; exact prior.1.1
  | some d =>
    dsimp only at tail
    have plain := h.2.2 table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked,c1,check,r⟩ := run_bind_ok tail
    have same' := checkedWriteVector _ _ check
    have p : Inputs c1.kernel := same' ▸ prior
    cases checked <;> dsimp only at r
    · cases r; exact p.1.1
    · exact writevTarget h.1.1 d plain space _ _ _ p.2.1 p.1 r
theorem transfer_rows {k nr raw answers cpu r} (m : Rows k) (ready : Files.DeliveryReady k)
    (sockets : OnlyVsockSockets k) (targets : CallerTargets k) (member : nr.toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Rows r.kernel := by
  have run (op : RawArguments → SysM Outcome) (n : BitVec 64)
      (which : catalog.lookup n = some (fun a => growingStacks (op a)))
      (body : ∀ {c l : Context} {out}, Inputs c.kernel → (op raw).run c = .ok (out,l) → Rows l.kernel)
      (run_ : Syscalls.execute k n raw answers cpu = .ok r) : Rows r.kernel := by
    apply Masked.dispatch m which _ run_
    exact fun accepted => Contracts.Sink.growing_stacks_preserves _ Inputs Rows (fun _ _ _ => body)
      (fun _ a b c d e h => grow h a b c d e) ⟨⟨m,ready⟩,sockets,targets⟩ accepted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with eq|eq|eq|eq
  · rw [show nr = 0 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Read.execute (.decode a)) 0 rfl (readBody _) ran
  · rw [show nr = 1 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Write.execute (.decode a)) 1 rfl (writeBody _) ran
  · rw [show nr = 19 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Readv.execute (.decode a)) 19 rfl (readvBody _) ran
  · rw [show nr = 20 from BitVec.eq_of_toNat_eq eq] at ran
    exact run (fun a => Writev.execute (.decode a)) 20 rfl (writevBody _) ran
end IO
end ProvableZdr.Gate.Proof.MaskSteps
