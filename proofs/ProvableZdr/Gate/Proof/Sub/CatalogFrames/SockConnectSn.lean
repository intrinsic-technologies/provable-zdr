import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockBase
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SnRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KvmLeaves

/-! # connect keeps the files and creates no KVM object (row 42, `SN`)

Row 42's footprint is `{ files := false }`: besides the tty half, the walk of `SN` (sealed pages,
no KVM object; `handlerFrame_of_sn`). On main (lean-x86) `connect` is AF_VSOCK's alone and
only changes sockets and the tasks' waits. Each subroutine is walked once. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 2000000 in
theorem sn_heldSocket (x1) : Walk.Act SN (Socket.heldSocket x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_heldSocket)

set_option maxHeartbeats 2000000 in
theorem sn_readErrorAnswer (x1) : Walk.Act SN (readErrorAnswer? x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_readErrorAnswer)

set_option maxHeartbeats 4000000 in
theorem sn_readUserBytes (x1 x2) : Walk.Act SN (readUserBytes x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_readUserBytes)

set_option maxHeartbeats 4000000 in
theorem sn_openDescription (x1) : Walk.Act SN (Files.openDescription? x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_openDescription)

set_option maxHeartbeats 2000000 in
theorem sn_block (x1) : Walk.Act SN (block x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_block)

set_option maxHeartbeats 4000000 in
theorem sn_vsockSetState (x1 x2) : Walk.Act SN ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) x1 x2) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_vsockSetState)

set_option maxHeartbeats 8000000 in
theorem sn_vsockConnect (x1 x2 x3 x4 x5 x6) : Walk.Act SN (Socket.Vsock.connect x1 x2 x3 x4 x5 x6) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_vsockConnect)

set_option maxHeartbeats 8000000 in
theorem sn_42 (x1) : Walk.Act SN (Socket.Connect.execute x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use sn_42)
end ProvableZdr.Gate.Proof.Sub.CatalogFrames
