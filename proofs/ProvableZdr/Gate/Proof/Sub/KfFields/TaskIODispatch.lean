import ProvableZdr.Gate.Proof.Sub.KfFields.TaskIORegular
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TaskIO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk
open FileIO (map)
variable {F : KernelData → Prop} [rules : RetryWalk.BodyEdits F] [edits : Edits F]
variable {k : KernelData} {table : FileTable}

omit edits in
theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    RetryWalk.Keeps F (Transfer.receive it addressed) := by
  intro ctx last out h ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show RetryWalk.Keeps F _ from ?_) h tail
  repeat' first | with_reducible apply TaskRetry.receive | with_reducible apply RetryWalk.read (Reads.errors _) | regular_io_step

omit edits in
theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    RetryWalk.Keeps F (Transfer.send it addressed) := by
  intro ctx last out h ran
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show RetryWalk.Keeps F _ from ?_) h tail
  repeat' first | with_reducible apply TaskRetry.send | with_reducible apply RetryWalk.read (Reads.errors _) | regular_io_step

omit edits in
theorem socketVector (fd : OpenFileId) (flags : BitVec 32) (address : BitVec 64)
    (count : BitVec 32) (write : Bool) : RetryWalk.Keeps F (Transfer.vector fd flags address count write) := by
  unfold Transfer.vector
  repeat' first
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | with_reducible apply socketSend
    | with_reducible apply socketReceive
    | regular_io_step

omit edits in
private theorem pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) (write : Bool) : RetryWalk.Keeps F (Pipe.vector file opened id addr count write) := by
  intro ctx last out h ran
  unfold Pipe.vector at ran
  obtain ⟨r,mid,checked,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ checked
  have hh : RetryWalk.State F mid.kernel := same ▸ h
  cases r with
  | failed err => cases tail; exact hh
  | empty => cases tail; exact hh
  | imported iter =>
    cases write
    · exact TaskRetry.readIterator _ _ _ _ _ hh tail
    · exact TaskRetry.writePass _ _ _ _ _ _ _ hh tail

omit edits in
private theorem pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    RetryWalk.Keeps F (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact Files.WriteActions.KernelKeeps.ret _
  · exact TaskRetry.writePass _ _ _ _ _ _ _

omit rules edits in
private theorem driverRead {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.read? = some method) (request : TransferRequest) : RetryWalk.Keeps F (method request) := by
  cases file <;> simp only [DriverFile.read?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem readTarget (h : RetryWalk.State F k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : ReadBuffer d buffer.toNat count.toNat) :
    RetryWalk.Keeps F (FileOperations.read d space buffer count access) := by
  unfold FileOperations.read
  split <;> first
    | exact readFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | (unfold Pipe.read; exact TaskRetry.readIterator _ _ _ _ _)
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverRead (by assumption) | regular_io_step
  · split <;> first | exact Files.WriteActions.KernelKeeps.ret _ | apply socketReceive

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : RetryWalk.State F ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : RetryWalk.State F last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : RetryWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : RetryWalk.State F c.kernel := (Transfers.checkedRead _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readTarget h d plain space _ _ _ after ran

private theorem readvTarget (h : RetryWalk.State F k) (d : DescriptorContext k table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    RetryWalk.Keeps F (FileOperations.readv d space vector count) := by
  unfold FileOperations.readv
  split <;> first
    | exact map _ (readvFile h d space vector count)
    | exact pipeVector _ _ _ _ _ false
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply driverRead (by assumption)
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | regular_io_step

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : RetryWalk.State F ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out, last)) : RetryWalk.State F last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, _, same, ran⟩ := Transfers.front ran
  have prior : RetryWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : RetryWalk.State F c.kernel := (Transfers.checkedReadVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readvTarget h d space _ _ after ran

omit rules edits in
private theorem driverWrite {file : DriverFile} {method : TransferRequest → SysM (BitVec 64)}
    (found : file.write? = some method) (request : TransferRequest) : RetryWalk.Keeps F (method request) := by
  cases file <;> simp only [DriverFile.write?] at found <;> cases found
  exact Files.WriteActions.KernelKeeps.ret _

private theorem writeTarget (h : RetryWalk.State F k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : WriteBuffer d buffer.toNat count.toNat) :
    RetryWalk.Keeps F (FileOperations.write d space buffer count access) := by
  unfold FileOperations.write
  split <;> first
    | exact writeFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact pipeWrite _ _ _ _ _
    | apply socketSend
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply driverWrite (by assumption) | regular_io_step

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out}
    (h : RetryWalk.State F ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : RetryWalk.State F last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : RetryWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : RetryWalk.State F c.kernel := (Transfers.checkedWrite _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writeTarget h d plain space _ _ _ after ran

private theorem writevTarget (h : RetryWalk.State F k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (addr : BitVec 64)
    (count : BitVec 32) (access : WriteAccess d) :
    RetryWalk.Keeps F (FileOperations.writev d space addr count access) := by
  unfold FileOperations.writev
  split <;> first
    | exact map _ (writevFile h d space addr count)
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector _ _ _ _ _ true
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply driverWrite (by assumption)
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | regular_io_step

private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out}
    (h : RetryWalk.State F ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out, last)) : RetryWalk.State F last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : RetryWalk.State F mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : RetryWalk.State F c.kernel := (Transfers.checkedWriteVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writevTarget h d plain space _ _ _ after ran


/-- Read, write, readv and writev can grow the stack, update a file mapping's backing,
copy to a user buffer, block on a socket or pipe, or deliver a signal. -/
theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (old : F s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : F r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have h : RetryWalk.State F s.external :=
    ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  have targets := callerTargets mi call
  have done_ {nr : BitVec 64} {f : RawArguments → SysM Outcome}
      (which : catalog.lookup nr = some (fun a => growingStacks (f a)))
      (keep : ∀ {c last out}, RetryWalk.State F c.kernel → Transfers.CallerTargets c.kernel →
        (f raw).run c = .ok (out,last) → RetryWalk.State F last.kernel)
      (run : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r) : F r.kernel := by
    suffices held : RetryWalk.State F r.kernel from held.1
    apply Walk.dispatch_noKvm (fun h : RetryWalk.State F _ => h.2.2.1) which _ run
    intro last out grow
    apply stack_retries (Q := fun _ k => RetryWalk.State F k) _ grow
    intro c next v g body
    have raised : RetryWalk.State F c.kernel := g.induct_state h fun _ id a n m upper prev => by
      have lifted := rules.grow upper prev.1
      unfold StackGrowth.grow at lifted ⊢
      split at lifted <;> rename_i eq <;> simp only [eq,ite_true] <;>
        exact ⟨lifted,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
    exact keep raised (g.induct_state targets (fun _ id a n m _ hh => hh.grow id a n m.permissions m.kind)) body
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Read.execute (.decode a)) rfl
      (fun h plain b => readBody _ h plain b) ran
  · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Write.execute (.decode a)) rfl
      (fun h plain b => writeBody _ h plain b) ran
  · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Readv.execute (.decode a)) rfl
      (fun h plain b => readvBody _ h b) ran
  · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
    exact done_ (f := fun a => Writev.execute (.decode a)) rfl
      (fun h plain b => writevBody _ h plain b) ran

end ProvableZdr.Gate.Proof.Sub.KfFields.TaskIO
