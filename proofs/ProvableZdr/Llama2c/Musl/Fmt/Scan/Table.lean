import ProvableZdr.Llama2c.Musl.Stdio.FormatArgs

open X86 X86Proofs LinuxUser LinuxUserProofs

/-! # musl's `__intscan` digit table in the frozen ELF

`table[1 + c]` is the digit value of the character `c` (255 for non-digits
and for EOF, `c = -1`). The bytes are checked against the ELF. -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

set_option maxRecDepth 16384

/-- The 257 bytes at `table` (0x414980). -/
def scanTable : List UInt8 := [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 255, 255, 255, 255, 255, 255, 255, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 255, 255, 255, 255, 255, 255, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

theorem scanTable_length : scanTable.length = 257 := rfl

theorem scanTable_elf :
    Stdio.Formats.runqElf.toListFrom (0x414980 - 0x400000) 257 = scanTable := by decide +kernel

/-- An uppercase hexadecimal digit, as the tokenizer's byte pieces use. -/
def isHex (b : UInt8) : Bool := (48 ≤ b.toNat ∧ b.toNat ≤ 57) || (65 ≤ b.toNat ∧ b.toNat ≤ 70)

/-- Its value. -/
def hexValue (b : UInt8) : Nat := if b.toNat ≤ 57 then b.toNat - 48 else b.toNat - 55

theorem table_hex : ∀ b : UInt8, isHex b = true → scanTable[1 + b.toNat]! = UInt8.ofNat (hexValue b) := by
  decide +kernel

theorem table_eof : scanTable[0]! = 255 := rfl

theorem hex_facts : ∀ b : UInt8, isHex b = true →
    hexValue b < 16 ∧ ¬ (b.toNat - 9 ≤ 4 ∧ 9 ≤ b.toNat) ∧ b.toNat ≠ 32 ∧ b.toNat ≠ 43 ∧ b.toNat ≠ 45 ∧
      (b.toNat ||| 32) ≠ 120 := by
  decide +kernel

/-- `vfscanf`'s two jump-table words on the release path, as the ELF has them:
the `'X'` entry of the conversion table (`0x414848 + 4 * ('X' - 'A')`, offset
`-18709`, target `0x40ff33`) and the `hh` entry of the size table (`0x414940`,
offset `-18858`, target `0x40ff96`). Little-endian, these are `0xffffb6eb` and
`0xffffb656`. -/
theorem jumpX_elf : Stdio.Formats.runqElf.toListFrom (0x4148a4 - 0x400000) 4 = [0xeb, 0xb6, 0xff, 0xff] := by
  decide +kernel

theorem jumpHH_elf : Stdio.Formats.runqElf.toListFrom (0x414940 - 0x400000) 4 = [0x56, 0xb6, 0xff, 0xff] := by
  decide +kernel

/-- The `.rodata` the release path reads, as the ELF has it: the digit table
and `vfscanf`'s two jump-table words (`jumpX_elf`, `jumpHH_elf`). All of it lies
in the 477 bytes from `0x4148a4`. C supplies this at the call site: it is
read-only data of the loaded image. -/
structure TableAt (m : KernelData) : Prop where
  read : Readable m 4278656#64 257
  bytes : ∀ i < 257, memLoad m (4278656#64 + BitVec.ofNat 64 i) 8 = (scanTable[i]!).toBitVec
  jumpXRead : Readable m 4278436#64 4
  jumpX : memLoad m 4278436#64 32 = 4294948587#32
  jumpHHRead : Readable m 4278592#64 4
  jumpHH : memLoad m 4278592#64 32 = 4294948438#32

end ProvableZdr.Llama2c.Musl.Fmt.Scan
