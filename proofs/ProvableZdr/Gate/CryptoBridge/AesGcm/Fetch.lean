import ProvableZdr.Gate.CryptoBridge.AesGcm.Image
import ProvableZdr.Gate.Proof.Crypto.Operation
import LinuxUserProofs.Step.MemoryModel

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs.Bridge
open _root_.AesGcm.Spec.Program

/-- Execute permission for each byte of the linked AES text in this address space. -/
def ExecutableText (space : AddressSpace) : Prop :=
  ∀ a, 0x30000000 ≤ a → a < 0x3000aaaf →
    ∃ m, space.mappingAt? a = some m ∧ m.pagePermissions.execute = true

/-- All instruction bytes in the chosen entry RAM belong to the invocation's watch. -/
theorem watched_site {s r} (v : Proof.Crypto.EntryView s r) (fp : Proof.Crypto.Footprint v .aesGcm)
    (loaded : ProgramLoaded r) {pc bytes} (site : aesText.Site pc bytes) :
    ∀ j < bytes.length, v.watch (BitVec.ofNat 64 (pc + j)) := by
  intro j hj
  obtain ⟨lo, hi⟩ := site_extent site
  apply fp.ram
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Option.isSome_iff_exists.mpr ⟨_, loaded_site loaded site j hj⟩

/-- Fetching a designated instruction on the selected processor reads exactly the
bytes of the RAM image. The address-space hypothesis is only execute permission. -/
theorem fetch_site {watch r k} (obs : Ascon.AtCPU watch r k) (loaded : ProgramLoaded r)
    {bytes} (site : aesText.Site r.RIP.toNat bytes)
    (watched : ∀ j < bytes.length, watch (BitVec.ofNat 64 (r.RIP.toNat + j)))
    (exec : ExecutableText (LinuxUserProofs.Memory.space k.external)) :
    CodeIn (codeRange k.RIP bytes) k := by
  intro x member
  obtain ⟨j, rfl⟩ := (mem_codeRange_iff _ _ _).mp member
  obtain ⟨lo, hi⟩ := site_extent site
  let a := r.RIP.toNat + j.val
  have bound : a < 0x3000aaaf := by dsimp [a]; have := j.isLt; omega
  have natA : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have addr : BitVec.add k.RIP (BitVec.ofNat 64 j.val) = BitVec.ofNat 64 a := by
    change BitVec.add k.RIP _ = BitVec.ofNat 64 (r.RIP.toNat + j.val)
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, show r.RIP = k.RIP from obs.rip] <;> simp
  obtain ⟨m, mapped, executable⟩ := exec a (by dsimp [a]; omega) bound
  obtain ⟨_, _, _, _, val⟩ := obs.bytes _ (watched j.val j.isLt)
  have cell := loaded_site loaded site j.val j.isLt
  change r.external[BitVec.ofNat 64 a]? = _ at cell val
  rw [cell] at val
  rw [natA] at val
  change (BitVec.add k.RIP (BitVec.ofNat 64 j.val)).toNat < memoryLimit KernelData ∧
    LinuxUserProofs.CodeByte k.external (BitVec.add k.RIP (BitVec.ofNat 64 j.val)) bytes[j.val]
  rw [addr, natA]
  exact ⟨by change a < 2^47; omega, m, by simpa only [natA] using mapped, executable, by
    simpa only [natA] using (Option.some.inj val).symm⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
