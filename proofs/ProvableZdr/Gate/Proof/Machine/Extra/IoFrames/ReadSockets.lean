import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadTargets

/-! An AF_VSOCK receive preserves the filesystem tree. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Handlers Quiet.Handlers.Walk Sub.CatalogFrames KernelFrame

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem vsockReceive a r : Walk.Act Same (Socket.Vsock.receive a r) :=
  Walk.Act.of_from fun _ => by unfold Socket.Vsock.receive; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (vsockReceive _ _))

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.ReadTree
