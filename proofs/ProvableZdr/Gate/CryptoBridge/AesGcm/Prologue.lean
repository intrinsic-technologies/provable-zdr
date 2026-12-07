import ProvableZdr.Gate.Proof.Crypto.BridgeEntry
import ProvableZdr.Gate.CryptoBridge.DecodedStack
import ProvableZdr.Gate.CryptoBridge.AesGcm.Preservation
import ProvableZdr.Gate.CryptoBridge.AesGcm.Footprint
import ProvableZdr.Gate.CryptoBridge.Interleaving
import LinuxUserProofs.Process.SyscallPrefix

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open _root_.AesGcm.Spec.Program Spec.Gate

theorem ram_fetch {r : RamState} (loaded : ProgramLoaded r) {p : BitVec 64} {bytes}
    (site : aesText.Site p.toNat bytes) : CodeIn (codeRange p bytes) r := by
  intro x member
  obtain ⟨j, rfl⟩ := (mem_codeRange_iff _ _ _).mp member
  have bound := (site_extent site).2
  have lt : p.toNat + j.val < 2^32 := by have := j.isLt; omega
  have addr := ofNat_toNat_add p j.val
  have byte := loaded_site loaded site j.val j.isLt
  rw [addr] at byte
  refine ⟨?_, byte⟩
  change (p + BitVec.ofNat 64 j.val).toNat < 2^32
  rw [← addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact lt

end ProvableZdr.Gate.CryptoBridge.AesGcm
