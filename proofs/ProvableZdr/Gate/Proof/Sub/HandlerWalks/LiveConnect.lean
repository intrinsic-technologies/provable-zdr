import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWalk
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockConnect

/-! # `connect` keeps `PipeFrame`

The walk of `SockConnectSn` for `PipeFrame`. In lean-x86, `connect`
is AF_VSOCK's alone and only changes sockets and the tasks' waits. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

set_option maxHeartbeats 2000000 in
theorem pf_heldSocket (x1) : Walk.Act PipeFrame (Socket.heldSocket x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_heldSocket)

set_option maxHeartbeats 2000000 in
theorem pf_readErrorAnswer (x1) : Walk.Act PipeFrame (readErrorAnswer? x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_readErrorAnswer)

set_option maxHeartbeats 4000000 in
theorem pf_readUserBytes (x1 x2) : Walk.Act PipeFrame (readUserBytes x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_readUserBytes)

set_option maxHeartbeats 4000000 in
theorem pf_openDescription (x1) : Walk.Act PipeFrame (Files.openDescription? x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_openDescription)

set_option maxHeartbeats 2000000 in
theorem pf_block (x1) : Walk.Act PipeFrame (block x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_block)

set_option maxHeartbeats 4000000 in
theorem pf_vsockSetState (x1 x2) : Walk.Act PipeFrame ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_vsockSetState)

set_option maxHeartbeats 8000000 in
theorem pf_vsockConnect (x1 x2 x3 x4 x5 x6) : Walk.Act PipeFrame (Socket.Vsock.connect x1 x2 x3 x4 x5 x6) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_vsockConnect)

set_option maxHeartbeats 8000000 in
theorem pf_42 (x1) : Walk.Act PipeFrame (Socket.Connect.execute x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use pf_42)
end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
