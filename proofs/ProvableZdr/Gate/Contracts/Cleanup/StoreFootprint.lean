import LinuxUserProofs.Process.ScatterFrame
import ProvableZdr.Gate.Contracts.Cleanup.TerminalScrub
import LinuxUserProofs.Bridge.Call

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86.UserProcess X86Proofs

def applyByteStores (sp : AddressSpace) (back : BackingStore) (writes : List (Nat × UInt8)) : BackingStore :=
  writes.foldl (fun b x => LinuxUserProofs.Memory.writeByte sp b x.1 x.2) back

end ProvableZdr.Gate.Proof.Cleanup
