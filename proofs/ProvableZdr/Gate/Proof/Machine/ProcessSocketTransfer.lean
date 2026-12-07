import ProvableZdr.Gate.Proof.Machine.ProcessIO
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetrySend

namespace ProvableZdr.Gate.Proof.Procs.TransferCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUserProofs Walk
open Retry

variable {origin : KernelData} {tid child}

theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    Keeps origin tid child (Transfer.receive it addressed) := by
  intro ctx last out h ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.sockets held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Keeps origin tid child _ from ?_) h tail
  repeat' first | with_reducible apply Keeps.receive | with_reducible apply Keeps.read (Reads.errors _) | retry_step

theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    Keeps origin tid child (Transfer.send it addressed) := by
  intro ctx last out h ran
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, held, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol h.sockets held
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Keeps origin tid child _ from ?_) h tail
  repeat' first | with_reducible apply Keeps.sendPass | with_reducible apply Keeps.read (Reads.errors _) | retry_step

theorem socketVector (fd : OpenFileId) (flags : BitVec 32) (address : BitVec 64)
    (count : BitVec 32) (write : Bool) : Keeps origin tid child (Transfer.vector fd flags address count write) := by
  unfold Transfer.vector
  repeat' first
    | with_reducible apply Keeps.read (Reads.importIovecs ..)
    | with_reducible apply socketSend
    | with_reducible apply socketReceive
    | retry_step

end ProvableZdr.Gate.Proof.Procs.TransferCall
