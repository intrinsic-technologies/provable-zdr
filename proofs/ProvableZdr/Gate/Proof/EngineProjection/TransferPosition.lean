import ProvableZdr.Gate.Proof.EngineProjection.RegularIOPosition
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.IO
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Fields.File7 KernelFrame
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Socket Walk
open Sub.KfFields
variable {k : KernelData} {table : FileTable}

theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    Retry.Acts (Transfer.receive it addressed) := by
  intro ctx last out h ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Retry.Acts _ from ?_) h tail
  repeat' first | with_reducible apply Retry.receive | with_reducible apply RetryWalk.read (Reads.errors _) | regular_io_step

theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    Retry.Acts (Transfer.send it addressed) := by
  intro ctx last out h ran
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.2.2.2 held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Retry.Acts _ from ?_) h tail
  repeat' first | with_reducible apply Retry.send | with_reducible apply RetryWalk.read (Reads.errors _) | regular_io_step

theorem socketVector (fd : OpenFileId) (flags : BitVec 32) (address : BitVec 64)
    (count : BitVec 32) (write : Bool) : Retry.Acts (Transfer.vector fd flags address count write) := by
  unfold Transfer.vector
  repeat' first
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | with_reducible apply socketSend
    | with_reducible apply socketReceive
    | regular_io_step

private theorem pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) (write : Bool) : Retry.Acts (Pipe.vector file opened id addr count write) := by
  intro ctx last out h ran
  unfold Pipe.vector at ran
  obtain ⟨r,mid,checked,tail⟩ := run_bind_ok ran
  have same := Reads.importIovecs _ _ checked
  have hh : Retry.State mid.kernel := same ▸ h
  cases r with
  | failed err => cases tail; exact hh
  | empty => cases tail; exact hh
  | imported iter =>
    cases write
    · exact Retry.readIterator _ _ _ _ _ hh tail
    · exact Retry.writePass _ _ _ _ _ _ _ hh tail

private theorem pipeWrite (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buf count : BitVec 64) :
    Retry.Acts (Pipe.write file opened id buf count) := by
  unfold Pipe.write
  dsimp only
  split
  · exact Files.WriteActions.KernelKeeps.ret _
  · exact Retry.writePass _ _ _ _ _ _ _

private theorem readTarget (h : Retry.State k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : ReadBuffer d buffer.toNat count.toNat) :
    Retry.Acts (FileOperations.read d space buffer count access) := by
  unfold FileOperations.read
  split <;> first
    | exact readFile h d space buffer count
    | exact (plain.1 _ (by assumption)).elim
    | exact (plain.2.1 _ (by assumption)).elim
    | exact (plain.2.2 _ (by assumption)).elim
    | (unfold Pipe.read; exact Retry.readIterator _ _ _ _ _)
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  · unfold DriverFile.transferGap
    repeat' first | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.driverRead) (by assumption) | regular_io_step
  · split <;> first | exact Files.WriteActions.KernelKeeps.ret _ | apply socketReceive

private theorem readBody (args : Read.Arguments) {ctx last : Context} {out}
    (h : Retry.State ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Read.execute args).run ctx = .ok (out, last)) : Retry.State last.kernel := by
  unfold Read.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Retry.State mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : Retry.State c.kernel := (Transfers.checkedRead _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readTarget h d plain space _ _ _ after ran

private theorem readvTarget (h : Retry.State k) (d : DescriptorContext k table)
    (space : AddressSpace) (vector : BitVec 64) (count : BitVec 32) :
    Retry.Acts (FileOperations.readv d space vector count) := by
  unfold FileOperations.readv
  split <;> first
    | exact FileIO.map _ (readvFile h d space vector count)
    | exact pipeVector _ _ _ _ _ false
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.driverRead) (by assumption)
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | regular_io_step

private theorem readvBody (args : Readv.Arguments) {ctx last : Context} {out}
    (h : Retry.State ctx.kernel)
    (ran : (Readv.execute args).run ctx = .ok (out, last)) : Retry.State last.kernel := by
  unfold Readv.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, _, same, ran⟩ := Transfers.front ran
  have prior : Retry.State mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : Retry.State c.kernel := (Transfers.checkedReadVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact readvTarget h d space _ _ after ran

private theorem writeTarget (h : Retry.State k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (buffer count : BitVec 64)
    (access : WriteBuffer d buffer.toNat count.toNat) :
    Retry.Acts (FileOperations.write d space buffer count access) := by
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
    repeat' first | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.driverWrite) (by assumption) | regular_io_step

private theorem writeBody (args : Write.Arguments) {ctx last : Context} {out}
    (h : Retry.State ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Write.execute args).run ctx = .ok (out, last)) : Retry.State last.kernel := by
  unfold Write.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Retry.State mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : Retry.State c.kernel := (Transfers.checkedWrite _ _ _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writeTarget h d plain space _ _ _ after ran

private theorem writevTarget (h : Retry.State k) (d : DescriptorContext k table)
    (plain : Transfers.TransferTarget d.openFile.target) (space : AddressSpace) (addr : BitVec 64)
    (count : BitVec 32) (access : WriteAccess d) :
    Retry.Acts (FileOperations.writev d space addr count access) := by
  unfold FileOperations.writev
  split <;> first
    | exact FileIO.map _ (writevFile h d space addr count)
    | exact (plain.1 _ (by assumption)).elim
    | exact pipeVector _ _ _ _ _ true
    | apply socketVector
    | exact Files.WriteActions.KernelKeeps.stop _
    | skip
  unfold DriverFile.transferGap
  repeat' first
    | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch ProvableZdr.Gate.Proof.Sub.KfFields.FileIO.driverWrite) (by assumption)
    | with_reducible apply RetryWalk.read (Reads.importIovecs ..)
    | regular_io_step

private theorem writevBody (args : Writev.Arguments) {ctx last : Context} {out}
    (h : Retry.State ctx.kernel) (targets : Transfers.CallerTargets ctx.kernel)
    (ran : (Writev.execute args).run ctx = .ok (out, last)) : Retry.State last.kernel := by
  unfold Writev.execute at ran
  have ran := Transfers.run_get_bind ran
  dsimp only at ran
  obtain ⟨table, space, d, mid, found, same, ran⟩ := Transfers.front ran
  have prior : Retry.State mid.kernel := same ▸ h
  cases d <;> dsimp only at ran
  · cases ran; exact prior
  · rename_i d
    have plain := targets table d.descriptor d.entry d.openFile found d.descriptorPresent d.openFilePresent
    obtain ⟨checked, c, check, ran⟩ := run_bind_ok ran
    have after : Retry.State c.kernel := (Transfers.checkedWriteVector _ _ check) ▸ prior
    cases checked <;> dsimp only at ran
    · cases ran; exact after
    · exact writevTarget h d plain space _ _ _ after ran


/-- Read, write, readv and writev can grow the stack, update a file mapping's backing,
copy to a user buffer, block on a socket or pipe, or deliver a signal. -/
theorem dispatch {s : KernelState} {tid answers r} (mi : MachineInv s) (old : Retry.Good s.external)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Retry.Good r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have h : Retry.State s.external :=
    ⟨old, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  have targets := callerTargets mi call
  have done_ {nr : BitVec 64} {f : RawArguments → SysM Outcome}
      (which : catalog.lookup nr = some (fun a => growingStacks (f a)))
      (keep : ∀ {c last out}, Retry.State c.kernel → Transfers.CallerTargets c.kernel →
        (f raw).run c = .ok (out,last) → Retry.State last.kernel)
      (run : Syscalls.execute s.external nr raw answers (Engine.cpuInfo P) = .ok r) : Retry.Good r.kernel := by
    suffices held : Retry.State r.kernel from held.1
    apply Walk.dispatch_noKvm (fun h : Retry.State _ => h.2.2.1) which _ run
    intro last out grow
    apply stack_retries (Q := fun _ k => Retry.State k) _ grow
    intro c next v g body
    have raised : Retry.State c.kernel := g.induct_state h fun _ id a n m upper prev => by
      unfold StackGrowth.grow
      split <;> exact ⟨⟨prev.1.bounded⟩,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,
        ⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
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

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition.IO
