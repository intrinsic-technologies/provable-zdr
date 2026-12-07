import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part21 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a654 0x41 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a657 0x41 0xc3 0xe (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a65b 0x45 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a65e 0x41 0xd2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_rex_effect_step 0x2000a661 0x41 0xea 0x3 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a665 0x45 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (add_m32_r32_rex_effect_step 0x2000a668 0x44 (by simp [RexNoWPrefix]) 6 (.sib 4 none 0 (.d8 4)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a66d 0x45 0xf2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (mov_m32_r32_effect_step 0x2000a670 0x44 (by simp [RexNoWPrefix]) 2 (.sib 4 none 0 (.d8 72)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (shr_r32_imm8_rex_effect_step 0x2000a675 0x41 0xee 0xa (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a679 0x41 0xce (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x2000a67c 0 (.sib 4 none 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a67f 0x44 0xf0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a682 0x44 0xe9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000a685 0xc1 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a688 0x45 0xea (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a68b 0x41 0xc2 0x15 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a68f 0x41 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a692 0x44 0xe9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000a695 0xc1 0x7 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a698 0x44 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a69b 0x45 0xe2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a69e 0x45 0xfa (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000a6a1 0x45 0xea (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a6a4 0x45 0xfa (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a6a7 0x41 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a6aa 0x41 0xf3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a6ad 0x41 0xc3 0x1e (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a6b1 0x45 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a6b4 0x41 0xf2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a6b7 0x41 0xc2 0x13 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (Lea32.lea_r32_effect_step 0x2000a6bb 0x42 (by simp [RexNoWPrefix]) 5 (.sib 1 (some 9) 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x2000a6bf 0xc5 0xa831c66d rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000a6c5 0xf1 rfl) (by x86_local),
    CheckedInstruction.store (mov_m64_r64_effect_step 0x2000a6c7 0x48 (by simp [RexWPrefix]) 6 (.sib 4 none 0 (.d8 40)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000a6cc 0xc1 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a6cf 0x45 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a6d2 0x44 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a6d5 0x45 0xc2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000a6d8 0x41 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a6db 0x45 0xc6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a6de 0x41 0xde (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000a6e1 0x41 0xf6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a6e4 0x45 0xd6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a6e7 0x41 0xce (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a6ea 0x41 0xd2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a6ed 0x41 0xc2 0xf (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000a6f1 0xef rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000a6f3 0xd1 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000a6f5 0xc1 0xd rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a6f8 0x41 0xee (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a6fb 0x41 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a6fe 0x41 0xc3 0x19 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a702 0x44 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a705 0x41 0xc2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000a708 0x41 0xc2 0xe (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a70c 0x45 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000a70f 0x41 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_rex_effect_step 0x2000a712 0x41 0xe9 0x3 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000a716 0x45 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (add_m32_r32_effect_step 0x2000a719 2 (.sib 4 none 0 (.d32 140)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000a720 0x41 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (mov_m32_r32_effect_step 0x2000a723 0x44 (by simp [RexNoWPrefix]) 1 (.sib 4 none 0 (.d8 112)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x2000a728 0xea 0xa rfl rfl) (by x86_local)]

def part21Bytes : List UInt8 :=
  [0x41,0x89,0xd3,0x41,0xc1,0xc3,0xe,0x45,0x31,0xd3,0x41,0x89,0xd2,0x41,0xc1,0xea,0x3,0x45,0x31,0xda,0x44,0x1,0x74,0x24,0x4,0x45,0x1,0xf2,0x44,0x89,0x54,0x24,0x48,0x41,0xc1,0xee,0xa,0x41,0x31,0xce,0x8b,0x4,0x24,0x44,0x1,0xf0,0x44,0x89,0xe9,0xc1,0xc1,0x1a,0x45,0x89,0xea,0x41,0xc1,0xc2,0x15,0x41,0x31,0xca,0x44,0x89,0xe9,0xc1,0xc1,0x7,0x44,0x31,0xd1,0x45,0x89,0xe2,0x45,0x31,0xfa,0x45,0x21,0xea,0x45,0x31,0xfa,0x41,0x1,0xc1,0x41,0x89,0xf3,0x41,0xc1,0xc3,0x1e,0x45,0x1,0xd1,0x41,0x89,0xf2,0x41,0xc1,0xc2,0x13,0x42,0x8d,0x2c,0x9,0x81,0xc5,0x6d,0xc6,0x31,0xa8,0x89,0xf1,0x48,0x89,0x74,0x24,0x28,0xc1,0xc1,0xa,0x45,0x31,0xda,0x44,0x31,0xd1,0x45,0x89,0xc2,0x41,0x21,0xda,0x45,0x89,0xc6,0x41,0x31,0xde,0x41,0x21,0xf6,0x45,0x31,0xd6,0x41,0x1,0xce,0x41,0x89,0xd2,0x41,0xc1,0xc2,0xf,0x1,0xef,0x89,0xd1,0xc1,0xc1,0xd,0x41,0x1,0xee,0x41,0x89,0xc3,0x41,0xc1,0xc3,0x19,0x44,0x31,0xd1,0x41,0x89,0xc2,0x41,0xc1,0xc2,0xe,0x45,0x31,0xda,0x41,0x89,0xc1,0x41,0xc1,0xe9,0x3,0x45,0x31,0xd1,0x1,0x94,0x24,0x8c,0x0,0x0,0x0,0x41,0x1,0xd1,0x44,0x89,0x4c,0x24,0x70,0xc1,0xea,0xa]

set_option maxRecDepth 4096 in
theorem part21_bytes [Bindings] : part21.flatMap CheckedInstruction.bytes = part21Bytes  := by
  rfl

def part21Layout : List (BitVec 64 × Nat) :=
  [(0x2000a654, 3), (0x2000a657, 4), (0x2000a65b, 3), (0x2000a65e, 3), (0x2000a661, 4), (0x2000a665, 3), (0x2000a668, 5), (0x2000a66d, 3), (0x2000a670, 5), (0x2000a675, 4), (0x2000a679, 3), (0x2000a67c, 3), (0x2000a67f, 3), (0x2000a682, 3), (0x2000a685, 3), (0x2000a688, 3), (0x2000a68b, 4), (0x2000a68f, 3), (0x2000a692, 3), (0x2000a695, 3), (0x2000a698, 3), (0x2000a69b, 3), (0x2000a69e, 3), (0x2000a6a1, 3), (0x2000a6a4, 3), (0x2000a6a7, 3), (0x2000a6aa, 3), (0x2000a6ad, 4), (0x2000a6b1, 3), (0x2000a6b4, 3), (0x2000a6b7, 4), (0x2000a6bb, 4), (0x2000a6bf, 6), (0x2000a6c5, 2), (0x2000a6c7, 5), (0x2000a6cc, 3), (0x2000a6cf, 3), (0x2000a6d2, 3), (0x2000a6d5, 3), (0x2000a6d8, 3), (0x2000a6db, 3), (0x2000a6de, 3), (0x2000a6e1, 3), (0x2000a6e4, 3), (0x2000a6e7, 3), (0x2000a6ea, 3), (0x2000a6ed, 4), (0x2000a6f1, 2), (0x2000a6f3, 2), (0x2000a6f5, 3), (0x2000a6f8, 3), (0x2000a6fb, 3), (0x2000a6fe, 4), (0x2000a702, 3), (0x2000a705, 3), (0x2000a708, 4), (0x2000a70c, 3), (0x2000a70f, 3), (0x2000a712, 4), (0x2000a716, 3), (0x2000a719, 7), (0x2000a720, 3), (0x2000a723, 5), (0x2000a728, 3)]

theorem part21_layout [Bindings] : InstructionTrace.layout part21 = part21Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part21_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0xa654 215 = part21Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
