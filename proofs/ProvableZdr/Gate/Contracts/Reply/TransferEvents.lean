import ProvableZdr.Gate.Contracts.Reply.HandlerEvents

namespace ProvableZdr.Gate.Contracts.Reply.TransferEvents
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket HandlerEvents

theorem keepForIn {α β : Type} (xs : List α) (b : β) (f : α → β → SysM (ForInStep β))
    (keep : ∀ x y, KeepsEvents (f x y)) : KeepsEvents (forIn xs b f) := by
  induction xs generalizing b with
  | nil => apply keepPure
  | cons x rest ih =>
    rw [List.forIn_cons]
    apply keepBind (keep x b)
    rintro (b|b)
    · apply keepPure
    · apply ih

theorem ended (addr bytes n full) : KeepsEvents (writeUserBytesEnd addr bytes n full) := by
  unfold writeUserBytesEnd setKernel
  repeat' first | apply keepAccess | apply keepSpace | apply keepShort | handler_event_step

theorem counted (addr bytes n full) : KeepsEvents (writeUserBytesWithCount addr bytes n full) := by
  unfold writeUserBytesWithCount
  repeat' first | apply ended | handler_event_step

theorem scatter (buffers bytes count) : KeepsEvents (Files.scatterWithCount buffers bytes count) := by
  unfold Files.scatterWithCount
  repeat' first | apply ended | refine keepForIn _ _ _ (fun _ _ => ?_) | handler_event_step

theorem keepCount : KeepsEvents readCount := by
  unfold readCount
  repeat' handler_event_step

theorem keepDiscard {α : Type} {op : SysM α} (keep : KeepsEvents op) : KeepsEvents (discard op) :=
  show KeepsEvents (op >>= fun _ => pure PUnit.unit) from keepBind keep (fun _ => keepPure _)

/-- The bound the pipe read pass (lean-x86) puts on the reply's count. -/
theorem keepOfCount (available n : Nat) : KeepsEvents (Pipe.ReadChoice.ofCount available n) := by
  unfold Pipe.ReadChoice.ofCount
  repeat' handler_event_step

theorem blocking (w) : KeepsEvents (block w) := by
  unfold block getSyscallEntry modifyCurrentTask modifyKernel getCurrentTask getCurrent
  repeat' handler_event_step

local macro "unfold_private_io " mod:ident name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes name.getId.eraseMacroScopes)))

local macro "pipe_primitive" : tactic => `(tactic|
  first
    | apply keepCount
    | apply keepOfCount
    | (with_reducible apply keepDiscard)
    | (intro _ _ ran; exact keepDiscard (scatter _ _ _) ran)
    | apply scatter
    | apply blocking
    | (unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe)
    | (unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf)
    | (unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe)
    | (unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters)
    | (unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders)
    | unfold modifyKernel
    | handler_event_step)

private theorem pipeReadPass (file opened id buffers n first) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers n first) := by
  unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
  repeat' pipe_primitive

theorem pipeRead (file opened id buf count) : KeepsEvents (Pipe.read file opened id buf count) := by
  unfold Pipe.read
  unfold_private_io LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator
  repeat' first | apply pipeReadPass | pipe_primitive

theorem pipeReadResume (file buffers n) : KeepsEvents (Pipe.resumeRead file buffers n) := by
  unfold Pipe.resumeRead
  repeat' first | apply pipeReadPass | pipe_primitive

theorem vsockHeld (file) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  unfold_private_io LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held
  unfold heldSocket
  repeat' handler_event_step

private theorem vsockWait (iter w) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) iter w) := by
  unfold_private_io LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor
  unfold getCurrentTask
  repeat' first | apply blocking | handler_event_step

private theorem vsockSet (id state) : KeepsEvents
    ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id state) := by
  unfold_private_io LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState
  unfold modifyKernel
  repeat' handler_event_step

/-- AF_VSOCK receive moves queued bytes into user buffers and consumes the copied prefix of the
receive queue. -/
theorem vsockRead (iter resuming) : KeepsEvents (Vsock.receive iter resuming) := by
  unfold Vsock.receive
  repeat' first
    | apply vsockHeld
    | apply vsockWait
    | apply vsockSet
    | apply scatter
    | apply keepCount
    | handler_event_step

theorem vsockReadResume (iter int) : KeepsEvents (Vsock.resumeTransfer iter false int) := by
  unfold Vsock.resumeTransfer getCurrentTask
  simp only [Bool.not_false,ite_true,ite_false,Bool.false_eq_true]
  repeat' first | apply vsockRead | apply vsockHeld | handler_event_step

theorem vsockConnectResume (file int) : KeepsEvents (Vsock.resumeConnect file int) := by
  unfold Vsock.resumeConnect getCurrentTask
  repeat' first | apply vsockHeld | apply vsockSet | apply blocking | handler_event_step

end ProvableZdr.Gate.Contracts.Reply.TransferEvents
