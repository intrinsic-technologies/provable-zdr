import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockBase

/-! # Tty walk of the stream EPIPE path

`Stream.brokenPipe` is walked once and registered as an `hwalk_lemma`. Main (lean-x86)
has AF_VSOCK alone, so the ancillary-data and Unix stream walks are gone. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 4000000 in
theorem tk_streamBrokenPipe (x1 x2) : Walk.Act TtyKept (Socket.Stream.brokenPipe x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_streamBrokenPipe)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
