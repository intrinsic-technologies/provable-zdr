import ProvableZdr.Gate.CryptoBridge.FootprintInterval
import ProvableZdr.Gate.CryptoBridge.Return
import X86Proofs.Instructions.Push.Triple
import LinuxUserProofs.VM.LoadStack

namespace ProvableZdr.Gate.CryptoBridge.AesGcm

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

/-- The current address space survives a first-try ordinary instruction with its tables frame. -/
theorem space_of_tables {s u : KernelState} (tables : KernelTables s u) :
    LinuxUserProofs.Memory.space u.external = LinuxUserProofs.Memory.space s.external := by rw [tables]; rfl

end ProvableZdr.Gate.CryptoBridge.AesGcm
