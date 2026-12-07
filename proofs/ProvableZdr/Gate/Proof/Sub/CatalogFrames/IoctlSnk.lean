import ProvableZdr.Gate.Proof.Sub.CatalogFrames.IoctlSnkA

/-! # ioctl (row 16): the files and no-KVM walk

The tty, socket and NSM requests are walked in their own declarations and registered as
`hwalk_lemma`s. The KVM requests are never walked: under `NoKvm` no descriptor reaches a KVM
driver (`from_kvmDescriptor`, `from_kvmDriver`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

set_option maxHeartbeats 8000000 in
theorem snk_ioctl a : Walk.Act SNk (Ioctl.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
