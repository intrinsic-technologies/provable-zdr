import LinuxUserProofs.VM.LoadStack
import LinuxUserProofs.Bridge.Memory
import ProvableZdr.Gate.CryptoBridge.KernelFrame
import ProvableZdr.Gate.Proof.BootModel

namespace ProvableZdr.Gate.CryptoBridge

open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate

/-- Virtual addresses of this space which resolve to the same backing byte are equal. -/
def SeparateBacking (space : AddressSpace) : Prop :=
  ∀ a b loc, LinuxUserProofs.Memory.location space a = some loc → LinuxUserProofs.Memory.location space b = some loc → a = b

theorem SeparateBacking.noWriteAlias {space} (h : SeparateBacking space)
    (watch : BitVec 64 → Prop) (w : BitVec 64) : NoWriteAlias watch space w := by
  intro a _ distinct loc wloc aloc
  exact distinct (BitVec.toNat_inj.mp (h _ _ loc wloc aloc))

end ProvableZdr.Gate.CryptoBridge
