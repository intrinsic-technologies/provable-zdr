import Prelude.Bytes.Include
import LinuxUser.Machine.Forms

namespace ProvableZdr.Gate.CryptoBridge

open LinuxUser LinuxUser.Machine
open Prelude.Bytes

/-- Length at each designated instruction start; zero elsewhere. Offsets index the
linked text section. The bytes that the checker inspects always come from the release ELF. -/
structure Text where
  base : Nat
  fileOffset : Nat
  lengths : Chunked

def p256Text : Text := ⟨0x100000, 0x1000, include_chunked_bytes "Sites/P256.bin"⟩
def hkdfText : Text := ⟨0x20000000, 0x2b000, include_chunked_bytes "Sites/Hkdf.bin"⟩
def aesText : Text := ⟨0x30000000, 0x4a000, include_chunked_bytes "Sites/AesGcm.bin"⟩

/-- The release input, shared definitionally with the gate statement's ELF. -/
def release : Chunked := include_chunked_bytes "../../../program/zdr-gate.elf"

def Text.bytes (im : Text) (offset n : Nat) : List UInt8 :=
  release.toListFrom (im.fileOffset + offset) n

/-- One-byte integer opcode families used by the linked sections. For groups that
also contain far transfers or transactional encodings, check the ModRM extension. -/
private def plainInteger (op : Opcode) : Bool :=
  let b := op.byte
  let group := (op.modrm.getD 0).toNat / 8 % 8
  (b ≤ 0x3d && b.toNat % 8 ≤ 5) || (0x50 ≤ b && b ≤ 0x5f) ||
    b == 0x63 || (0x68 ≤ b && b ≤ 0x6b) || (0x70 ≤ b && b ≤ 0x7f) ||
    (0x80 ≤ b && b ≤ 0x85 && b != 0x82) || (0x88 ≤ b && b ≤ 0x8b) ||
    b == 0x8d || b == 0x90 || b == 0xa4 || b == 0xa5 || (0xa8 ≤ b && b ≤ 0xab) ||
    (0xb0 ≤ b && b ≤ 0xbf) || b == 0xc0 || b == 0xc1 || b == 0xc3 ||
    ((b == 0xc6 || b == 0xc7) && op.modrm.isSome && group == 0) ||
    (0xd0 ≤ b && b ≤ 0xd3) || b == 0xe8 || b == 0xe9 || b == 0xeb ||
    b == 0xf6 || b == 0xf7 || (b == 0xfe && group ≤ 1) ||
    (b == 0xff && [0, 1, 2, 4, 6].contains group)

/-- Check the encoding family before inspecting the opcode map. The model's opcode
reader uses the same map numbers for legacy escapes and VEX/EVEX. XOP's leading 8F
does not belong to the one-byte allowlist. Exclude F3 0F BD (LZCNT depends on CPUID). -/
def eligible (bytes : List UInt8) : Bool :=
  match opcodeAt (fun i => bytes[i]?) 0 with
  | none => false
  | some op =>
    let lead := (bytes.dropWhile isPrefix).head?
    let plain := op.map == 0 && lead == some op.byte && plainInteger op
    let escaped := op.map == 1 && lead == some 0x0f &&
      (op.byte == 0x1f || (0x40 ≤ op.byte && op.byte ≤ 0x4f) ||
       (0x80 ≤ op.byte && op.byte ≤ 0x9f) || [0xa4, 0xa5, 0xac, 0xad, 0xaf,
         0xb6, 0xb7, 0xbe, 0xbf].contains op.byte || (op.byte == 0xbd && !op.repz) ||
       (0xc8 ≤ op.byte && op.byte ≤ 0xcf))
    (plain || escaped) && (op.refusal.isNone &&
      (op.modrm.isSome || (op.map != 1 || (op.byte != 0x01 && op.byte != 0xc7))))

example : eligible [0xc5, 0xf8, 0x90, 0xc1] = false ∧
    eligible [0x62, 0xf1, 0x7c, 0x08, 0x90, 0xc1] = false ∧
    eligible [0x8f, 0xe8, 0x78, 0x90, 0xc1] = false ∧
    eligible [0xf3, 0x0f, 0xbd, 0xc0] = false := by decide +kernel

def Text.checkSite (im : Text) (offset : Nat) : Bool :=
  let n := (im.lengths.getD offset).toNat
  n == 0 || (n ≤ 15 && offset + n ≤ im.lengths.size && eligible (im.bytes offset n))

def checkRange (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => test (start + n) && checkRange test start n

theorem of_checkRange {test start n}
    (ok : checkRange test start n = true) (j : Nat) (lt : j < n) : test (start + j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last, earlier⟩ := Bool.and_eq_true_iff.mp ok
    by_cases eq : j = n
    · exact eq ▸ last
    · exact ih earlier (by omega)

/-- A section-relative candidate start and the exact bytes at the linked virtual address. -/
def Text.Site (im : Text) (pc : Nat) (bytes : List UInt8) : Prop :=
  ∃ i < im.lengths.size, pc = im.base + i ∧ (im.lengths.getD i).toNat ≠ 0 ∧
    bytes = im.bytes i (im.lengths.getD i).toNat

def CheckedBlocks (test : Nat → Bool) (width : Nat) : Nat → Prop
  | 0 => True
  | n+1 => CheckedBlocks test width n ∧ checkRange test (n * width) width = true

theorem CheckedBlocks.atOffset {test width n} (h : CheckedBlocks test width n) :
    ∀ i < n * width, test i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    by_cases earlier : i < n * width
    · exact ih h.1 i earlier
    · rw [Nat.succ_mul] at hi
      have result := of_checkRange h.2 (i - n * width) (by omega)
      rwa [Nat.add_sub_of_le (Nat.le_of_not_gt earlier)] at result

theorem eligible_of_blocks {im : Text} {width n}
    (blocks : CheckedBlocks im.checkSite width n) (bound : im.lengths.size ≤ n * width)
    {pc bytes} (site : im.Site pc bytes) : eligible bytes = true := by
  obtain ⟨i, hi, _, positive, rfl⟩ := site
  have tested := blocks.atOffset i (Nat.lt_of_lt_of_le hi bound)
  simp [Text.checkSite, positive] at tested
  exact tested.2

end ProvableZdr.Gate.CryptoBridge
