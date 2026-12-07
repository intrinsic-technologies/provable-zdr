import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlBase

/-! # ioctl (row 16): the tty walk of the KVM system requests -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem tk_kvmSystem r a : Walk.Act TtyKept (Kvm.executeSystem r a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_kvmSystem _ _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
