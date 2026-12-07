import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part12 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f14 0x45 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009f17 0x41 0xc3 0xf (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.store (mov_m32_r32_effect_step 0x20009f1b 0x44 (by simp [RexNoWPrefix]) 3 (.sib 4 none 0 (.d8 4)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x20009f20 0x44 0xcd (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f23 0x45 0xd4 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009f26 0x41 0xc4 0xd (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009f2a 0xcd rfl) (by x86_local),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x20009f2c 1 (.sib 4 none 0 (.d8 96)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f30 0x41 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009f33 0x41 0xc2 0x19 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009f37 0xf5 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009f39 0xc1 0xe rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f3c 0x41 0xce (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.load (mov_r64_m64_effect_step 0x20009f3f 0x48 (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d8 88)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009f44 0xd1 rfl) (by x86_local),
    CheckedInstruction.store (mov_m64_r64_effect_step 0x20009f46 0x48 (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d8 88)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x20009f4b 6 (.sib 4 none 0 (.d8 8)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009f4f 0xf1 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009f51 0xc1 0x19 rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009f54 0xd5 rfl) (by x86_local),
    CheckedInstruction.store (mov_m64_r64_effect_step 0x20009f56 0x48 (by simp [RexWPrefix]) 5 (.sib 4 none 0 (.d32 208)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009f5e 0xf2 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009f60 0xc2 0xe rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009f63 0xd5 rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009f65 0xc7 rfl) (by x86_local),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x20009f67 2 (.sib 4 none 0 (.d8 12)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f6b 0x41 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009f6e 0x41 0xc1 0x19 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009f72 0xc2 0xe rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009f75 0xd8 rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x20009f77 0xe8 0x3 rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f7a 0x41 0xc0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.load (mov_r32_m32_effect_step 0x20009f7d 0x44 (by simp [RexNoWPrefix]) 3 (.sib 4 none 0 (.d8 52)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009f82 0x44 0xd8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009f85 0xc0 0x19 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009f88 0x41 0xf8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (mov_m32_r32_effect_step 0x20009f8b 0x44 (by simp [RexNoWPrefix]) 0 (.sib 4 none 0 (.d32 184)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009f93 0x41 0xc3 0xe (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.load (xor_r32_m32_effect_step 0x20009f97 0x44 (by simp [RexNoWPrefix]) 4 (.sib 4 none 0 (.d8 4)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.store (mov_m32_r32_effect_step 0x20009f9c 0x44 (by simp [RexNoWPrefix]) 4 (.sib 4 none 0 (.d32 180)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x20009fa4 7 (.sib 4 none 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009fa7 0xfe rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009fa9 0xc6 0x19 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009fac 0x45 0xd6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (mov_m32_r32_effect_step 0x20009faf 0x44 (by simp [RexNoWPrefix]) 6 (.sib 4 none 0 (.d32 164)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009fb7 0x41 0xfe (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009fba 0x41 0xc6 0xe (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009fbe 0xcd rfl) (by x86_local),
    CheckedInstruction.store (store32_legacy_effect_step 0x20009fc0 5 (.sib 4 none 0 (.d32 160)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x20009fc7 5 (.sib 4 none 0 (.d8 16)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009fcb 0xe9 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009fcd 0xc1 0x19 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009fd0 0x44 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.store (store32_legacy_effect_step 0x20009fd3 2 (.sib 4 none 0 (.d32 156)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009fda 0xea rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009fdc 0xc2 0xe rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009fdf 0x41 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.load (mov_r32_m32_effect_step 0x20009fe2 0x44 (by simp [RexNoWPrefix]) 2 (.sib 4 none 0 (.d8 100)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009fe7 0x44 0xd7 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009fea 0xc7 0x19 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009fed 0x41 0xf6 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009ff0 0x44 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009ff3 0xc0 0xe rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009ff6 0xca rfl) (by x86_local)]

def part12Bytes : List UInt8 :=
  [0x45,0x89,0xd3,0x41,0xc1,0xc3,0xf,0x44,0x89,0x5c,0x24,0x4,0x44,0x21,0xcd,0x45,0x89,0xd4,0x41,0xc1,0xc4,0xd,0x31,0xcd,0x8b,0x4c,0x24,0x60,0x41,0x89,0xca,0x41,0xc1,0xc2,0x19,0x1,0xf5,0xc1,0xc1,0xe,0x41,0x89,0xce,0x48,0x8b,0x4c,0x24,0x58,0x1,0xd1,0x48,0x89,0x4c,0x24,0x58,0x8b,0x74,0x24,0x8,0x89,0xf1,0xc1,0xc1,0x19,0x1,0xd5,0x48,0x89,0xac,0x24,0xd0,0x0,0x0,0x0,0x89,0xf2,0xc1,0xc2,0xe,0x89,0xd5,0x31,0xc7,0x8b,0x54,0x24,0xc,0x41,0x89,0xd1,0x41,0xc1,0xc1,0x19,0xc1,0xc2,0xe,0x89,0xd8,0xc1,0xe8,0x3,0x41,0x89,0xc0,0x44,0x8b,0x5c,0x24,0x34,0x44,0x89,0xd8,0xc1,0xc0,0x19,0x41,0x31,0xf8,0x44,0x89,0x84,0x24,0xb8,0x0,0x0,0x0,0x41,0xc1,0xc3,0xe,0x44,0x33,0x64,0x24,0x4,0x44,0x89,0xa4,0x24,0xb4,0x0,0x0,0x0,0x8b,0x3c,0x24,0x89,0xfe,0xc1,0xc6,0x19,0x45,0x31,0xd6,0x44,0x89,0xb4,0x24,0xa4,0x0,0x0,0x0,0x41,0x89,0xfe,0x41,0xc1,0xc6,0xe,0x31,0xcd,0x89,0xac,0x24,0xa0,0x0,0x0,0x0,0x8b,0x6c,0x24,0x10,0x89,0xe9,0xc1,0xc1,0x19,0x44,0x31,0xca,0x89,0x94,0x24,0x9c,0x0,0x0,0x0,0x89,0xea,0xc1,0xc2,0xe,0x41,0x31,0xc3,0x44,0x8b,0x54,0x24,0x64,0x44,0x89,0xd7,0xc1,0xc7,0x19,0x41,0x31,0xf6,0x44,0x89,0xd0,0xc1,0xc0,0xe,0x31,0xca]

set_option maxRecDepth 4096 in
theorem part12_bytes [Bindings] : part12.flatMap CheckedInstruction.bytes = part12Bytes  := by
  rfl

def part12Layout : List (BitVec 64 × Nat) :=
  [(0x20009f14, 3), (0x20009f17, 4), (0x20009f1b, 5), (0x20009f20, 3), (0x20009f23, 3), (0x20009f26, 4), (0x20009f2a, 2), (0x20009f2c, 4), (0x20009f30, 3), (0x20009f33, 4), (0x20009f37, 2), (0x20009f39, 3), (0x20009f3c, 3), (0x20009f3f, 5), (0x20009f44, 2), (0x20009f46, 5), (0x20009f4b, 4), (0x20009f4f, 2), (0x20009f51, 3), (0x20009f54, 2), (0x20009f56, 8), (0x20009f5e, 2), (0x20009f60, 3), (0x20009f63, 2), (0x20009f65, 2), (0x20009f67, 4), (0x20009f6b, 3), (0x20009f6e, 4), (0x20009f72, 3), (0x20009f75, 2), (0x20009f77, 3), (0x20009f7a, 3), (0x20009f7d, 5), (0x20009f82, 3), (0x20009f85, 3), (0x20009f88, 3), (0x20009f8b, 8), (0x20009f93, 4), (0x20009f97, 5), (0x20009f9c, 8), (0x20009fa4, 3), (0x20009fa7, 2), (0x20009fa9, 3), (0x20009fac, 3), (0x20009faf, 8), (0x20009fb7, 3), (0x20009fba, 4), (0x20009fbe, 2), (0x20009fc0, 7), (0x20009fc7, 4), (0x20009fcb, 2), (0x20009fcd, 3), (0x20009fd0, 3), (0x20009fd3, 7), (0x20009fda, 2), (0x20009fdc, 3), (0x20009fdf, 3), (0x20009fe2, 5), (0x20009fe7, 3), (0x20009fea, 3), (0x20009fed, 3), (0x20009ff0, 3), (0x20009ff3, 3), (0x20009ff6, 2)]

theorem part12_layout [Bindings] : InstructionTrace.layout part12 = part12Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part12_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0x9f14 228 = part12Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
