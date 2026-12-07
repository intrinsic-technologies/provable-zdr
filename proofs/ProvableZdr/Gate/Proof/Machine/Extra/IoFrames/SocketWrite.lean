import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeFileSystem
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadSockets

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Sub.CatalogFrames

private theorem brokenPipe_tree n flags : Walk.Act ReadTree.Same (Socket.Stream.brokenPipe n flags) := by
  intro ctx last out ran
  exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.PipeFileSystem
    ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.stream_tree)
    ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait
      ProvableZdr.Gate.Proof.Quiet.Retry.Streams.brokenPipe) n flags (ctx := ctx) (.fields (.refl _) (.refl _)) ran)

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "brokenPipe"; with_reducible exact Walk.From.of_act (brokenPipe_tree _ _)))

set_option maxHeartbeats 2500000 in
private theorem vsock_tree it : Walk.Act ReadTree.Same (Socket.Vsock.send it) :=
  Walk.Act.of_from fun _ => by unfold Socket.Vsock.send; repeat' jwalk

local macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| (walk_head "Vsock.send"; with_reducible exact Walk.From.of_act (vsock_tree _)))

/-- The selected socket's recorded protocol rules out descriptor passing. All
VSOCK send outcomes preserve the file tree, including a fatal broken pipe. -/
theorem socket_write_tree {c last : Context} {out} (it : SocketTransfer) (addressed : Bool)
    (sockets : OnlyVsockSockets c.kernel) (run : (Socket.Transfer.send it addressed).run c = .ok (out,last)) :
    ReadTree.Same c.kernel last.kernel := by
  unfold Socket.Transfer.send at run
  obtain ⟨⟨id,sock⟩,mid,held,tail⟩ := Walk.run_bind_ok run
  obtain ⟨rfl,st,kind⟩ := Files.held_socket_protocol sockets held
  dsimp only at tail
  try simp only [kind] at tail
  suffices act : Quiet.Handlers.Walk.From ReadTree.Same mid.kernel _ from act (ctx := mid) rfl tail
  repeat' jwalk

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
