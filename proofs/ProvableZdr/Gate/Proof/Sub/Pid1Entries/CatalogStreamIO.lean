import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRetryIO
import ProvableZdr.Gate.Proof.Machine.ProcessSocketTransfer

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Socket Walk
open Files.WriteActions (KernelKeeps)
variable {base : KernelData}
private abbrev Keeps {α : Type} := @KernelKeeps (RetryIO.StateAt base) α

private theorem reads {α} {op : SysM α} (quiet : Reads op) : Keeps (base := base) op :=
  fun held ran => quiet ran ▸ held

local macro "stream_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply reads (Reads.errors _)
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | split)

theorem socketReceive (it : SocketTransfer) (addressed : Bool) :
    Keeps (base := base) (Transfer.receive it addressed) := by
  intro ctx last out held ran
  unfold Transfer.receive at ran
  obtain ⟨⟨id, sock⟩, mid, lookup, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol held.2.2 lookup
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Keeps (base := base) _ from ?_) held tail
  repeat' first | with_reducible apply RetryIO.receive | stream_step

theorem socketSend (it : SocketTransfer) (addressed : Bool) :
    Keeps (base := base) (Transfer.send it addressed) := by
  intro ctx last out held ran
  unfold Transfer.send at ran
  obtain ⟨⟨id, sock⟩, mid, lookup, tail⟩ := run_bind_ok ran
  obtain ⟨rfl, st, kind⟩ := Files.held_socket_protocol held.2.2 lookup
  dsimp only at tail
  try simp only [kind] at tail
  apply (show Keeps (base := base) _ from ?_) held tail
  repeat' first | with_reducible apply RetryIO.send | stream_step

theorem pipeVector (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (addr : BitVec 64) (count : BitVec 32) (write : Bool) :
    Keeps (base := base) (Pipe.vector file opened id addr count write) := by
  intro ctx last out held ran
  unfold Pipe.vector at ran
  obtain ⟨result, mid, checked, tail⟩ := run_bind_ok ran
  have prior : RetryIO.StateAt base mid.kernel := Reads.importIovecs _ _ checked ▸ held
  cases result with
  | failed e => cases tail; exact prior
  | empty => cases tail; exact prior
  | imported it =>
    cases write
    · exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRetryIO
        ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.RetryIO.readIterator) _ _ _ _ _ prior tail
    · exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRetryIO
        ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.RetryIO.writePass) _ _ _ _ _ _ _ prior tail

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts.Catalog
