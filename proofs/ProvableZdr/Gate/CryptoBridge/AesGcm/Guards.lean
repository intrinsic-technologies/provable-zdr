import ProvableZdr.Gate.CryptoBridge.AesGcm.MemoryCuts
import LinuxUserProofs.Step.DataModel
import LinuxUserProofs.Step.Attempt
import LinuxUserProofs.Bridge.Memory

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs LinuxUser LinuxUserProofs

/-- The single data operand of each discovery cut, including the scaled index
and displacement which are evaluated in the live register file. -/
def MemoryCut.mode (c : MemoryCut) : AddrMode := c.encoding.mode

/-- Any fully watched low operand is readable in place by the LinuxUser decoder. -/
theorem read_of_watch {watch ram k} (observed : Bridge.Bytes watch ram
    (LinuxUserProofs.Memory.space k) k.backing) (a : BitVec 64) (n : Nat)
    (low : a.toNat + n ≤ 2^47) (cover : ∀ j < n, watch (a + BitVec.ofNat 64 j)) :
    Accessible .Memory_Read k a n := by
  intro j hj
  obtain ⟨_, m, mapped, perm, _⟩ := observed _ (cover j hj)
  have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add_of_lt (by rw [small]; omega), small] at mapped
  exact ⟨m, mapped, perm⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
