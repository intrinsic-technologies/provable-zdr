import ProvableZdr.Gate.Contracts.Cleanup.Lookup
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

abbrev ModelContentsPresent (k : KernelData) := (k.fileSystem.contents.get? 7).isSome = true

end ProvableZdr.Gate.Proof.Cleanup
