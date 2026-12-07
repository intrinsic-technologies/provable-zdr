import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockScm

/-! # Tty walks of vsock

Each operation is walked once and registered as an `hwalk_lemma`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 4000000 in
theorem tk_vsockHeld (x1) : Walk.Act TtyKept ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held) x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_vsockHeld)

set_option maxHeartbeats 8000000 in
theorem tk_vsockSend (x1) : Walk.Act TtyKept (Socket.Vsock.send x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_vsockSend)

set_option maxHeartbeats 8000000 in
theorem tks_vsockReceive (x1 x2) : Walk.Act TtyKept (Socket.Vsock.receive x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tks_vsockReceive)
end ProvableZdr.Gate.Proof.Sub.CatalogFrames
