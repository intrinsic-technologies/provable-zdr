import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlTtyKvmRun

/-! # ioctl (row 16): the tty walk of the KVM vCPU requests -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem tk_vcpuRequest i v m r a :
    Walk.Act TtyKept ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.executeVcpuRequest) i v m r a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (tk_vcpuRequest _ _ _ _ _))

set_option maxHeartbeats 8000000 in
theorem tk_kvmVcpu v r a : Walk.Act TtyKept (Kvm.executeVcpu v r a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tk_kvmVcpu _ _ _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
