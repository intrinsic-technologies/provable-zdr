import ProvableZdr.Gate.Contracts.Boot.Image
import P256.Spec.Program.Extracted.Sections
import Hkdf.Spec.Program.Extracted.Sections
import AesGcm.Spec.Program.Extracted.Sections
import X86Proofs.Program.Entry

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Prelude.Bytes X86Proofs

/-- One page-sized piece of an extracted section. A short final piece ignores
the following bytes in the ELF file. Each piece fits in a single 8 KiB chunk. -/
private def piece (d : Chunked) (page length : Nat) : Nat :=
  ((d.chunk (page / 2)) >>> (32768 * (page % 2))) % 2^(8 * length)

private def MatchesPages (d : Chunked) (filePage : Nat) : Prop :=
  ∀ page : Fin ((d.size + 4095) / 4096),
    let length := min 4096 (d.size - page.val * 4096)
    piece d page.val length = piece gateElf (filePage + page.val) length

private instance (d : Chunked) (filePage : Nat) : Decidable (MatchesPages d filePage) :=
  inferInstanceAs (Decidable (∀ _page : Fin ((d.size + 4095) / 4096), _))

private theorem getPiece {d : Chunked} (chunk : d.chunkSize = 8192) (base : d.base = 0)
    {i n : Nat} (bound : i < d.size) (within : i % 4096 < n) :
    d.getD i = UInt8.ofNat ((piece d (i / 4096) n) >>> (8 * (i % 4096))) := by
  rw [chunked_getD_eq_chunk bound, base, Nat.zero_add, chunk]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (BitVec.ofNat 8 _).getLsbD k = (BitVec.ofNat 8 _).getLsbD k
  have bits : 8 * (i % 4096) + k < 8*n := by omega
  have index : i / 4096 / 2 = i / 8192 := by omega
  have shift : 32768 * (i / 4096 % 2) + (8 * (i % 4096) + k) = 8*(i % 8192)+k := by omega
  simp only [piece, BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, bits, shift, index]

theorem elfByte (i : Nat) (low : i < gateElf.size) :
    Qemu.image.byte i = gateElf.getD i := by
  have within : (gateElf.base + i) % gateElf.chunkSize + 1 ≤ gateElf.chunkSize :=
    Nat.mod_lt _ (by decide)
  have file : Elf.inFile gateElf i 1 = true := decide_eq_true (show i+1 ≤ gateElf.size by omega)
  rw [chunked_getD_eq_chunk low]
  change ((Elf.read? gateElf i 1).map UInt8.ofNat).getD 0 = _
  simp only [Elf.read?, file, ↓reduceIte, Option.map_some, Option.getD_some]
  change UInt8.ofNat (gateElf.readLE i 1) = _
  simp only [Chunked.readLE, within, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat']

private theorem sectionByte {d : Chunked} {page : Nat}
    (cert : MatchesPages d page) (base : d.base = 0) (chunk : d.chunkSize = 8192)
    (file : page*4096 + d.size ≤ gateElf.size) {i : Nat} (low : i < d.size) :
    d.getD i = Qemu.image.byte (page*4096 + i) := by
  let n := min 4096 (d.size - i/4096 * 4096)
  have hi : i % 4096 < n := by dsimp [n]; omega
  have pos : page*4096 + i < gateElf.size := by omega
  have block : (page * 4096 + i) / 4096 = page + i / 4096 := by omega
  have off : (page * 4096 + i) % 4096 = i % 4096 := by omega
  have checked := cert ⟨i / 4096, by omega⟩
  rw [elfByte _ pos, getPiece chunk base low hi,
    getPiece (d := gateElf) rfl rfl pos (off.symm ▸ hi), block, off]
  exact congrArg (fun x => UInt8.ofNat (x >>> (8 * (i % 4096)))) checked

theorem p256_text (i : Nat) (bound : i < P256.Spec.Program.Extracted.textBytes.size) :
    P256.Spec.Program.Extracted.textBytes.getD i = Qemu.image.byte (0x1000 + i) :=
  sectionByte (page := 1) (by decide +kernel) rfl rfl (by decide +kernel) bound

theorem p256_rodata (i : Nat) (bound : i < P256.Spec.Program.Extracted.rodataBytes.size) :
    P256.Spec.Program.Extracted.rodataBytes.getD i = Qemu.image.byte (0x1e000 + i) :=
  sectionByte (page := 30) (by decide +kernel) rfl rfl (by decide +kernel) bound

theorem hkdf_text (i : Nat) (bound : i < Hkdf.Spec.Program.Extracted.textBytes.size) :
    Hkdf.Spec.Program.Extracted.textBytes.getD i = Qemu.image.byte (0x2b000 + i) :=
  sectionByte (page := 43) (by decide +kernel) rfl rfl (by decide +kernel) bound

theorem hkdf_rodata (i : Nat) (bound : i < Hkdf.Spec.Program.Extracted.rodataBytes.size) :
    Hkdf.Spec.Program.Extracted.rodataBytes.getD i = Qemu.image.byte (0x48000 + i) :=
  sectionByte (page := 72) (by decide +kernel) rfl rfl (by decide +kernel) bound

theorem aes_text (i : Nat) (bound : i < AesGcm.Spec.Program.Extracted.textBytes.size) :
    AesGcm.Spec.Program.Extracted.textBytes.getD i = Qemu.image.byte (0x4a000 + i) :=
  sectionByte (page := 74) (by decide +kernel) rfl rfl (by decide +kernel) bound

theorem aes_rodata (i : Nat) (bound : i < AesGcm.Spec.Program.Extracted.rodataBytes.size) :
    AesGcm.Spec.Program.Extracted.rodataBytes.getD i = Qemu.image.byte (0x55000 + i) :=
  sectionByte (page := 85) (by decide +kernel) rfl rfl (by decide +kernel) bound

end ProvableZdr.Gate.Proof.CallSetup
