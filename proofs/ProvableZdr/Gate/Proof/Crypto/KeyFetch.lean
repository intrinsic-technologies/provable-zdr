import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarStep
import ProvableZdr.Gate.Proof.Crypto.BodyDeployment
import ProvableZdr.Gate.Contracts.CallSetup.Sections

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Prelude Prelude.Bytes CryptoBridge Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A length marker is one byte. Only the last 255 offsets require an ELF-specific
calculation to rule out an instruction crossing the end of its text segment. -/
private theorem markerBound (w : Wrapper) {off} (within : off < w.text.lengths.size) :
    off + (w.text.lengths.getD off).toNat ≤ w.text.lengths.size := by
  have small := (w.text.lengths.getD off).toNat_lt
  by_cases room : off + 255 ≤ w.text.lengths.size
  · omega
  · let n := w.text.lengths.size
    have tail : ∀ j : Fin 255, n-255+j.val + (w.text.lengths.getD (n-255+j.val)).toNat ≤ n := by
      cases w <;> decide +kernel
    let j : Fin 255 := ⟨off - (n-255), by dsimp [n]; omega⟩
    have eq : n-255+j.val = off := by dsimp [n,j]; omega
    simpa only [eq] using tail j

private theorem fileFits (w : Wrapper) : w.text.fileOffset + w.text.lengths.size ≤ gateElf.size ∧
    w.text.base + w.text.lengths.size < 2^47 := by cases w <;> decide +kernel

/-- Every byte of the instruction lies in the deployed executable mapping, including
the final byte of instructions at the end of any of the three release images. -/
theorem fetchBodySite (w : Wrapper) {s : KernelState} {pc : BitVec 64} {bytes}
    (text : ExecutableText (LinuxUserProofs.Memory.space s.external) s.external.backing w.text)
    (site : w.text.Site pc.toNat bytes) : CodeIn (codeRange pc bytes) s := by
  obtain ⟨off, limit, pos, _, rfl⟩ := site
  intro x mem
  obtain ⟨j, rfl⟩ := (mem_codeRange_iff _ _ _).mp mem
  have len : j.val < (w.text.lengths.getD off).toNat := by
    simpa only [Text.bytes, chunked_toListFrom_length] using j.isLt
  have bound := markerBound w limit
  have fits := fileFits w
  have inside : off+j.val < w.text.lengths.size := by omega
  obtain ⟨m, _, mapped, _, exec, read⟩ := text _ inside
  have addr : (BitVec.add pc (BitVec.ofNat 64 j.val)).toNat = w.text.base + (off+j.val) := by
    change (pc.toNat + j.val % 2^64) % 2^64 = _
    rw [pos, Nat.mod_eq_of_lt (by omega : j.val < 2^64), Nat.mod_eq_of_lt (by omega)]
    omega
  have byte := CallSetup.elfByte (w.text.fileOffset + (off+j.val)) (by omega)
  change (BitVec.add pc (BitVec.ofNat 64 j.val)).toNat < 2^47 ∧ CodeByte _ _ _
  refine ⟨by rw [addr]; omega, m, addr ▸ mapped, exec, ?_⟩
  change LinuxUserProofs.Memory.byte _ _ (BitVec.add pc (BitVec.ofNat 64 j.val)).toNat = (w.text.bytes off _)[j.val]
  rw [addr, read, byte]
  simp [Text.bytes, Chunked.toListFrom, Nat.add_assoc, release_eq_gateElf]

/-- The raw program precondition supplies the complete read-only image, independently of
the arguments or the path that brought the bare processor to this instruction. -/
def KeyImageLoaded : Wrapper → RamState → Prop
  | .secretKey | .publicKey | .sec1 | .ecdh => P256.Spec.Program.Routines.ProgramLoaded
  | .extract | .expand => Hkdf.Spec.Program.ProgramLoaded
  | .openGcm | .sealGcm => _root_.AesGcm.Spec.Program.ProgramLoaded

private theorem slice_eq (text : Text) (raw : Chunked) {off n}
    (len : off+n ≤ text.lengths.size)
    (sectionByte : ∀ i < text.lengths.size, raw.getD i = release.getD (text.fileOffset + i)) :
    raw.toListFrom off n = text.bytes off n := by
  apply List.ext_getElem
  · simp [Text.bytes, chunked_toListFrom_length]
  · intro j hj _
    have pos : j < n := by simpa only [chunked_toListFrom_length] using hj
    simpa [Text.bytes, Chunked.toListFrom, Nat.add_assoc] using sectionByte (off+j) (by omega)

theorem ramBodySite (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm)
    {r : RamState} (loaded : KeyImageLoaded w r) {pc : BitVec 64} {bytes}
    (site : w.text.Site pc.toNat bytes) : CodeIn (codeRange pc bytes) r := by
  obtain ⟨off, limit, pos, _, rfl⟩ := site
  have stop := markerBound w limit
  have pcAddr : pc = BitVec.ofNat 64 w.text.base + BitVec.ofNat 64 off := by
    rw [← BitVec.ofNat_add, ← pos]; simp
  rw [pcAddr]
  cases w with
  | secretKey | publicKey | sec1 | ecdh =>
    apply P256.Proofs.Program.programText_slice (P256.Proofs.Program.programLoaded_codeIn loaded)
    · rw [Text.bytes, chunked_toListFrom_length]
      exact stop
    · rw [Text.bytes, chunked_toListFrom_length]
      apply slice_eq p256Text _ stop
      intro i hi
      exact (CallSetup.p256_text i hi).trans (CallSetup.elfByte _ (by change 0x1000+i < 359504; change i < 118431 at hi; omega))
  | extract | expand =>
    apply Hkdf.Proofs.Common.Machine.programText_slice (Hkdf.Proofs.Common.Machine.programLoaded_codeIn loaded)
    · rw [Text.bytes, chunked_toListFrom_length]
      exact stop
    · rw [Text.bytes, chunked_toListFrom_length]
      apply slice_eq hkdfText _ stop
      intro i hi
      exact (CallSetup.hkdf_text i hi).trans (CallSetup.elfByte _ (by change 0x2b000+i < 359504; change i < 115149 at hi; omega))
  | openGcm | sealGcm => exact False.elim (key rfl)

theorem keyLoadedAtEntry {w r args} (valid : (operation w).2.valid r args) : KeyImageLoaded w r := by
  cases w with
  | secretKey | publicKey | sec1 | ecdh | extract | expand =>
    obtain ⟨_, old⟩ := valid
    exact old.programLoaded
  | openGcm | sealGcm => exact valid.programLoaded

/-- Once the cursor identifies a registered row, both instruction fetches use the
same linked bytes. The RAM image comes from the raw primitive and the executable
mapping from the deployed process. -/
theorem keyRowFetch {w r s} (key : (operation w).2.image ≠ .aesGcm)
    (loaded : KeyImageLoaded w r) (resident : ExecutableText (LinuxUserProofs.Memory.space s.external) s.external.backing w.text)
    (ip : r.RIP = s.RIP) {row} (found : (keyBodyTable w key).lookup s.RIP.toNat = some row) :
    w.text.Site r.RIP.toNat row.bytes ∧ HoldsBytes r.external r.RIP.toNat row.bytes ∧
      CodeIn (codeRange row.pc row.bytes) r ∧ CodeIn (codeRange row.pc row.bytes) s := by
  obtain ⟨addr, instruction⟩ := BodyTable.at_pc found
  have rowPC : row.pc = s.RIP := BitVec.toNat_inj.mp addr
  have marked := AesGcm.site_of_instruction instruction
  have bare := ramBodySite w key loaded (pc := s.RIP) marked
  refine ⟨ip ▸ marked, ?_, rowPC ▸ bare, rowPC ▸ fetchBodySite w resident marked⟩
  intro j hj
  have cell := (bare _ (mem_codeRange _ _ j hj)).2
  rw [ip, BitVec.ofNat_add, BitVec.ofNat_toNat]
  exact cell

end ProvableZdr.Gate.Proof.Crypto
