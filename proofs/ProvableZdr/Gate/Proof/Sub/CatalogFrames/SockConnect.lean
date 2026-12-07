import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockRecord
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SockConnectSn

/-! # The frame of connect (row 42)

Footprint `{ files := false }`: the tty half (walked here) and `SN` (`SockConnectSn`), joined
by `handlerFrame_of_sn`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem tk_vsockConnect (x1 x2 x3 x4 x5 x6) : Walk.Act TtyKept (Socket.Vsock.connect x1 x2 x3 x4 x5 x6) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_vsockConnect)

set_option maxHeartbeats 8000000 in
theorem tk_42 (x1) : Walk.Act TtyKept (Socket.Connect.execute x1) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| hwalk_use tk_42)
theorem frame_42 : HandlerFrame 42 (fun raw => growingStacks (Socket.Connect.execute (Socket.Connect.Arguments.decode raw))) :=
  handlerFrame_of_sn rfl (fun _ => tty_growing (tk_42 _)) (fun _ => sn_growing (sn_42 _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
