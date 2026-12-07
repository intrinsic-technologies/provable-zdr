import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetrySignal
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetrySocket

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open LinuxUser.Syscalls.Socket

namespace Keeps
variable {origin : KernelData} {tid child}

theorem readBuffers (buffers : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Keeps origin tid child (LinuxUser.Syscalls.Files.readBuffers buffers n fault) := by
  have access (a addr len) : Keeps origin tid child (checkUserAccess a addr len) :=
    read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold LinuxUser.Syscalls.Files.readBuffers
  repeat' first | with_reducible apply access | with_reducible exact read Reads.space | retry_step

theorem current : Keeps origin tid child getCurrent := by
  apply read; unfold getCurrent; repeat' reads_step

theorem brokenPipe (n : Nat) (flags : BitVec 32) : Keeps origin tid child (Stream.brokenPipe n flags) := by
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | retry_step

theorem sendPass (it : SocketTransfer) : Keeps origin tid child (Vsock.send it) := by
  have emit (id output) : Keeps origin tid child (Network.emit id output) := by
    rintro _ _ _ h ⟨⟩; exact h
  have dropped {α : Type} {op : SysM α} (keeps : Keeps origin tid child op) : Keeps origin tid child (discard op) := by
    show Keeps origin tid child (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | retry_step
  have peek (m) : Keeps origin tid child (peekAnswers m) := by unfold peekAnswers; repeat' retry_step
  have gather (bs n) : Keeps origin tid child (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
      | with_reducible apply readBuffers
      | with_reducible apply read (Reads.succeeds _)
      | with_reducible exact peek _
      | with_reducible apply dropped
      | retry_step
  unfold Vsock.send
  repeat' first
    | with_reducible apply socketHeld
    | with_reducible apply brokenPipe
    | with_reducible apply read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setVsock
    | with_reducible apply socketWait
    | retry_step

theorem send (it : SocketTransfer) : Keeps origin tid child (Vsock.send it) := sendPass it

theorem resumeSend (it : SocketTransfer) (intr : Bool) : Keeps origin tid child (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | with_reducible apply socketHeld | retry_step
end Keeps

theorem resume_vsock_send {k : KernelData} {tid t e it answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.socket (.vsock (.send it))))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body _ chosen
  cases chosen <;> rename_i eq <;> cases eq <;> apply Keeps.resumeSend

end ProvableZdr.Gate.Proof.Procs.Retry
