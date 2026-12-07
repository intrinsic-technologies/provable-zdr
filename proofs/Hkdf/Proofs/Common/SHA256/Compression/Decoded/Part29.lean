import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu
import Hkdf.Proofs.Common.SHA256.Compression.Accumulator

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part29 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000ac5d 0x44 0xe2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000ac60 0x44 0xfe (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000ac63 0xd6 rfl) (by x86_local),
    CheckedInstruction.register (Lea32.lea_r32_legacy_effect_step 0x2000ac65 2 (.sib 0 (some 6) 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x2000ac68 0xc2 0x4d2c6dfc rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ac6e 0x44 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ac71 0xc0 0x1e rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ac74 0x44 0xd6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ac77 0xc6 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000ac7a 0xc6 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ac7c 0x44 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ac7f 0xc0 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000ac82 0xf0 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000ac84 0xce rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000ac86 0x44 0xc6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ac89 0x41 0xce (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000ac8c 0x45 0xc6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000ac8f 0x45 0xd6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000ac92 0x41 0xf6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000ac95 0xee rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ac97 0xc6 0xf rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000ac9a 0x41 0xc6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000ac9d 0xe8 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ac9f 0xc0 0xd rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000aca2 0x41 0xd5 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000aca5 0x44 0xff (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000aca8 0xc7 0x19 rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000acab 0x41 0xd6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000acae 0x44 0xfa (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000acb1 0xc2 0xe rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000acb4 0xf0 rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000acb6 0xfa rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000acb8 0x44 0xfe (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x2000acbb 0xee 0x3 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000acbe 0xd6 rfl) (by x86_local),
    CheckedInstruction.store (add_m32_r32_effect_step 0x2000acc0 5 (.sib 4 none 0 (.d8 112)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000acc4 0xee rfl) (by x86_local),
    CheckedInstruction.store (store32_legacy_effect_step 0x2000acc6 6 (.sib 4 none 0 (.d8 12)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000acca 0xea rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x2000accc 0xea 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000accf 0x44 0xee (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000acd2 0xc6 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000acd5 0xc2 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000acd7 0x44 0xe8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000acda 0xc0 0x15 rfl rfl) (by x86_local),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x2000acdd 5 (.sib 4 none 0 (.d8 80)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000ace1 0xd5 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ace3 0x44 0xea (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ace6 0xc2 0x7 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000ace9 0xf0 rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000aceb 0xc2 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000aced 0x44 0xd8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000acf0 0x44 0xc8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000acf3 0x44 0xe8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000acf6 0x44 0xc8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000acf9 0x41 0xec (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000acfc 0x41 0xc4 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (Lea32.lea_r32_effect_step 0x2000acff 0x42 (by simp [RexNoWPrefix]) 0 (.sib 2 (some 12) 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_eax_imm32_effect_step 0x2000ad03 0x53380d13) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ad08 0x44 0xf2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ad0b 0xc2 0x1e rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000ad0e 0x44 0xf6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000ad11 0xc6 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000ad14 0xd6 rfl) (by x86_local)]

def part29Bytes : List UInt8 :=
  [0x44,0x31,0xe2,0x44,0x1,0xfe,0x1,0xd6,0x8d,0x14,0x30,0x81,0xc2,0xfc,0x6d,0x2c,0x4d,0x44,0x89,0xd0,0xc1,0xc0,0x1e,0x44,0x89,0xd6,0xc1,0xc6,0x13,0x31,0xc6,0x44,0x89,0xd0,0xc1,0xc0,0xa,0x31,0xf0,0x89,0xce,0x44,0x21,0xc6,0x41,0x89,0xce,0x45,0x31,0xc6,0x45,0x21,0xd6,0x41,0x31,0xf6,0x89,0xee,0xc1,0xc6,0xf,0x41,0x1,0xc6,0x89,0xe8,0xc1,0xc0,0xd,0x41,0x1,0xd5,0x44,0x89,0xff,0xc1,0xc7,0x19,0x41,0x1,0xd6,0x44,0x89,0xfa,0xc1,0xc2,0xe,0x31,0xf0,0x31,0xfa,0x44,0x89,0xfe,0xc1,0xee,0x3,0x31,0xd6,0x1,0x6c,0x24,0x70,0x1,0xee,0x89,0x74,0x24,0xc,0x89,0xea,0xc1,0xea,0xa,0x44,0x89,0xee,0xc1,0xc6,0x1a,0x31,0xc2,0x44,0x89,0xe8,0xc1,0xc0,0x15,0x8b,0x6c,0x24,0x50,0x1,0xd5,0x44,0x89,0xea,0xc1,0xc2,0x7,0x31,0xf0,0x31,0xc2,0x44,0x89,0xd8,0x44,0x31,0xc8,0x44,0x21,0xe8,0x44,0x31,0xc8,0x41,0x1,0xec,0x41,0x1,0xc4,0x42,0x8d,0x4,0x22,0x5,0x13,0xd,0x38,0x53,0x44,0x89,0xf2,0xc1,0xc2,0x1e,0x44,0x89,0xf6,0xc1,0xc6,0x13,0x31,0xd6]

set_option maxRecDepth 4096 in
theorem part29_bytes [Bindings] : part29.flatMap CheckedInstruction.bytes = part29Bytes  := by
  rfl

def part29Layout : List (BitVec 64 × Nat) :=
  [(0x2000ac5d, 3), (0x2000ac60, 3), (0x2000ac63, 2), (0x2000ac65, 3), (0x2000ac68, 6), (0x2000ac6e, 3), (0x2000ac71, 3), (0x2000ac74, 3), (0x2000ac77, 3), (0x2000ac7a, 2), (0x2000ac7c, 3), (0x2000ac7f, 3), (0x2000ac82, 2), (0x2000ac84, 2), (0x2000ac86, 3), (0x2000ac89, 3), (0x2000ac8c, 3), (0x2000ac8f, 3), (0x2000ac92, 3), (0x2000ac95, 2), (0x2000ac97, 3), (0x2000ac9a, 3), (0x2000ac9d, 2), (0x2000ac9f, 3), (0x2000aca2, 3), (0x2000aca5, 3), (0x2000aca8, 3), (0x2000acab, 3), (0x2000acae, 3), (0x2000acb1, 3), (0x2000acb4, 2), (0x2000acb6, 2), (0x2000acb8, 3), (0x2000acbb, 3), (0x2000acbe, 2), (0x2000acc0, 4), (0x2000acc4, 2), (0x2000acc6, 4), (0x2000acca, 2), (0x2000accc, 3), (0x2000accf, 3), (0x2000acd2, 3), (0x2000acd5, 2), (0x2000acd7, 3), (0x2000acda, 3), (0x2000acdd, 4), (0x2000ace1, 2), (0x2000ace3, 3), (0x2000ace6, 3), (0x2000ace9, 2), (0x2000aceb, 2), (0x2000aced, 3), (0x2000acf0, 3), (0x2000acf3, 3), (0x2000acf6, 3), (0x2000acf9, 3), (0x2000acfc, 3), (0x2000acff, 4), (0x2000ad03, 5), (0x2000ad08, 3), (0x2000ad0b, 3), (0x2000ad0e, 3), (0x2000ad11, 3), (0x2000ad14, 2)]

theorem part29_layout [Bindings] : InstructionTrace.layout part29 = part29Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part29_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0xac5d 185 = part29Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
