import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockRecord

/-! # Tty frames of the socket transfers

`Transfer.send` and `Transfer.receive` dispatch to the vsock walks of `SockRecord`. The census
`write`, `writev`, `read` and `readv` on a socket go through them. `sendto` and `recvfrom` themselves are outside the reply census and have no row. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 4000000 in
theorem tk_transferSend (x1 x2) : Walk.Act TtyKept (Socket.Transfer.send x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_transferSend)

set_option maxHeartbeats 4000000 in
theorem tks_transferReceive (x1 x2) : Walk.Act TtyKept (Socket.Transfer.receive x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tks_transferReceive)

set_option maxHeartbeats 4000000 in
theorem tk_transferVector (x1 x2 x3 x4 x5) : Walk.Act TtyKept (Socket.Transfer.vector x1 x2 x3 x4 x5) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_transferVector)

set_option maxHeartbeats 8000000 in
theorem tk_transferExecute (x1 x2) : Walk.Act TtyKept ((privconst% LinuxUser.Syscalls.Socket.Transfer LinuxUser.Syscalls.Socket.Transfer.execute) x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_transferExecute)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
