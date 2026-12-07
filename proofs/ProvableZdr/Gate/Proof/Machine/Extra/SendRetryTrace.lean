import ProvableZdr.Gate.Proof.Machine.Extra.VsockRetryFile
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1Retry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket

namespace SendRetry
open Pid1Retry
open scoped Pid1Retry
section
variable {files : OpenFileTable → Prop}
local notation "Frames" => Keeps files

private theorem brokenPipe (n flags) : Frames (Stream.brokenPipe n flags) := by
  have current : Frames getCurrent := by apply Pid1Retry.read; unfold getCurrent; repeat' reads_step
  unfold Stream.brokenPipe
  repeat' first | with_reducible apply signal | with_reducible exact current | retry_caller

private theorem socketHeld (file : OpenFileId) : Frames ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) file) := by
  change Frames (Contracts.Wire.vsockHeld file)
  apply Pid1Retry.read
  unfold Contracts.Wire.vsockHeld heldSocket
  repeat' reads_step
  all_goals rintro _ _ _ ⟨⟩; rfl

private theorem waitFor (it : SocketTransfer) (w : VsockWait) :
    Reports files ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor) it w) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.waitFor))))
  repeat' retry_caller

private theorem send (it : SocketTransfer) : Reports files (Vsock.send it) := by
  have access (a addr len) : Frames (checkUserAccess a addr len) :=
    Pid1Retry.read fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  have buffers (bs n fault) : Frames (LinuxUser.Syscalls.Files.readBuffers bs n fault) := by
    unfold LinuxUser.Syscalls.Files.readBuffers
    repeat' first | with_reducible exact Pid1Retry.read Reads.space | with_reducible apply access | retry_caller
  have dropped {α : Type} {op : SysM α} (keeps : Frames op) : Frames (discard op) := by
    show Frames (op >>= fun _ => pure PUnit.unit); repeat' first | exact keeps | retry_caller
  have peek (m) : Frames (peekAnswers m) := by unfold peekAnswers; repeat' retry_caller
  have gather (bs n) : Frames (Message.gather bs n) := by
    unfold Message.gather
    repeat' first
        | with_reducible apply buffers
        | with_reducible apply Pid1Retry.read (Reads.succeeds _)
        | with_reducible exact peek _
        | with_reducible apply dropped
        | retry_caller
  have emit (id ev) : Frames (Network.emit id ev) := by rintro _ _ _ h ⟨⟩; exact h
  have setState (id st) : Frames ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    rintro _ _ _ h ⟨⟩; exact tables h
  unfold Vsock.send
  repeat' first
    | with_reducible apply waitFor
    | with_reducible apply Reports.kept (brokenPipe ..)
    | with_reducible apply brokenPipe
    | with_reducible apply socketHeld
    | with_reducible apply Pid1Retry.read (Reads.errors _)
    | with_reducible apply gather
    | with_reducible apply emit
    | with_reducible apply setState
    | retry_caller

private theorem resumeSend (it : SocketTransfer) (intr : Bool) : Reports files (Vsock.resumeTransfer it true intr) := by
  unfold Vsock.resumeTransfer
  simp only [ite_true]
  repeat' first | with_reducible apply send | with_reducible apply socketHeld | retry_caller

end
end SendRetry

/-- In the global init process a retried send may advance its iterator, retaining the same file
and send tag whenever PID 1 is still blocked after recording and releasing the old wait. -/
theorem retryTrace_send_tables {g m : KernelData} {t e it new saved wait}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (trace : Resume.RetryTrace g m pid1 t e (.socket (.vsock (.send it))))
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) :
    SendFile it.file wait ∧ m.openFiles = g.openFiles := by
  apply Pid1Retry.trace (files := (· = g.openFiles)) (by trivial) rfl global init _ _ trace found blocked
  · intro body chosen
    cases chosen with
    | interrupt eq => cases eq; exact ⟨SendRetry.resumeSend _ true,send_resume_file _ true⟩
    | retry eq => cases eq; exact ⟨SendRetry.resumeSend _ false,send_resume_file _ false⟩
    | signal eq => cases eq
  · rintro _ ⟨next,rfl,same⟩
    exact congrArg some same.symm

/-- The send tag and open-file ID after a PID-1 retry. -/
theorem retryTrace_send_file {g m : KernelData} {t e it new saved wait}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (trace : Resume.RetryTrace g m pid1 t e (.socket (.vsock (.send it))))
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved wait) :
    SendFile it.file wait := (retryTrace_send_tables global init trace found blocked).1

end ProvableZdr.Gate.Proof.Extra.KernelStop
