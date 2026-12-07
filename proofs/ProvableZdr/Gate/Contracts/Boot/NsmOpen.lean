import ProvableZdr.Gate.Contracts.Boot.Resources

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

def nsmMetadata (minor : Nat) := metadata (.device (.known .character ⟨10, minor⟩)) 0o600

end ProvableZdr.Gate.Proof.Boot
