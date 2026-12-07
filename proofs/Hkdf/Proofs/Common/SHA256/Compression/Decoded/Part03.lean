import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part03 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.load (mov_r64_m64_effect_step 0x20009882 0x4c (by simp [RexWPrefix]) 1 (.sib 4 none 0 (.d8 24)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.load (mov_r32_m32_effect_step 0x20009887 0x41 (by simp [RexNoWPrefix]) 5 (.base 9 (.d8 16)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (bswap_r32_effect_step 0x2000988b 5) (by x86_local),
    CheckedInstruction.store (store32_legacy_effect_step 0x2000988d 5 (.sib 4 none 0 (.d8 36)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009891 0x41 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x20009894 0x45 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009897 0xea rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009899 0x44 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000989c 0x41 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (not_r32_rex_effect_step 0x2000989f 0x41 0xd1 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x200098a2 0x45 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x200098a5 0x44 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x200098a8 0x44 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x200098ab 0xc2 0x3956c25b rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x200098b1 0x41 0xf9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x200098b4 0x41 0xc1 0x1e (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x200098b8 0x41 0xfb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x200098bb 0x41 0xc3 0x13 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x200098bf 0x45 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x200098c2 0xfd rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x200098c4 0xc5 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x200098c7 0x44 0xdd (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x200098ca 0x41 0xf3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x200098cd 0x41 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x200098d0 0x41 0xf1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x200098d3 0x41 0xc9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x200098d6 0x41 0xf9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x200098d9 0x45 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x200098dc 0x41 0xe9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x200098df 0xd0 rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x200098e1 0x41 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x200098e4 0xc2 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x200098e6 0xc2 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x200098e9 0x41 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x200098ec 0x41 0xc3 0x15 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x200098f0 0x41 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x200098f3 0xc2 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x200098f5 0xc2 0x7 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x200098f8 0x44 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.load (mov_r64_m64_effect_step 0x200098fb 0x4c (by simp [RexWPrefix]) 3 (.sib 4 none 0 (.d8 24)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.load (mov_r32_m32_effect_step 0x20009900 0x41 (by simp [RexNoWPrefix]) 5 (.base 11 (.d8 20)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (bswap_r32_effect_step 0x20009904 5) (by x86_local),
    CheckedInstruction.store (store32_legacy_effect_step 0x20009906 5 (.sib 4 none 0 (.d8 64)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000990a 0x41 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000990d 0x41 0xdb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009910 0x41 0xe8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009913 0x45 0xd8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009916 0x41 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (not_r32_rex_effect_step 0x20009919 0x41 0xd3 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000991c 0x45 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000991f 0x45 0xd8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009922 0x45 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009925 0x41 0xc3 0x1e (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009929 0x44 0xc2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x2000992c 0xc2 0x59f111f1 rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009932 0x45 0xc8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009935 0x41 0xc0 0x13 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009939 0x45 0xd8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000993c 0x45 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000993f 0x41 0xc3 0xa (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009943 0x45 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009946 0xfd rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_effect_step 0x20009948 0xf5 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000994a 0x41 0xf8 (by simp [RexNoWPrefix]) rfl) (by x86_local)]

def part03Bytes : List UInt8 :=
  [0x4c,0x8b,0x4c,0x24,0x18,0x41,0x8b,0x69,0x10,0xf,0xcd,0x89,0x6c,0x24,0x24,0x41,0x89,0xd9,0x45,0x21,0xd1,0x1,0xea,0x44,0x1,0xca,0x41,0x89,0xd9,0x41,0xf7,0xd1,0x45,0x21,0xc1,0x44,0x1,0xca,0x44,0x1,0xda,0x81,0xc2,0x5b,0xc2,0x56,0x39,0x41,0x89,0xf9,0x41,0xc1,0xc1,0x1e,0x41,0x89,0xfb,0x41,0xc1,0xc3,0x13,0x45,0x31,0xcb,0x89,0xfd,0xc1,0xc5,0xa,0x44,0x31,0xdd,0x41,0x89,0xf3,0x41,0x21,0xcb,0x41,0x89,0xf1,0x41,0x31,0xc9,0x41,0x21,0xf9,0x45,0x31,0xd9,0x41,0x1,0xe9,0x1,0xd0,0x41,0x1,0xd1,0x89,0xc2,0xc1,0xc2,0x1a,0x41,0x89,0xc3,0x41,0xc1,0xc3,0x15,0x41,0x31,0xd3,0x89,0xc2,0xc1,0xc2,0x7,0x44,0x31,0xda,0x4c,0x8b,0x5c,0x24,0x18,0x41,0x8b,0x6b,0x14,0xf,0xcd,0x89,0x6c,0x24,0x40,0x41,0x89,0xc3,0x41,0x21,0xdb,0x41,0x1,0xe8,0x45,0x1,0xd8,0x41,0x89,0xc3,0x41,0xf7,0xd3,0x45,0x21,0xd3,0x45,0x1,0xd8,0x45,0x89,0xcb,0x41,0xc1,0xc3,0x1e,0x44,0x1,0xc2,0x81,0xc2,0xf1,0x11,0xf1,0x59,0x45,0x89,0xc8,0x41,0xc1,0xc0,0x13,0x45,0x31,0xd8,0x45,0x89,0xcb,0x41,0xc1,0xc3,0xa,0x45,0x31,0xc3,0x89,0xfd,0x21,0xf5,0x41,0x89,0xf8]

set_option maxRecDepth 4096 in
theorem part03_bytes [Bindings] : part03.flatMap CheckedInstruction.bytes = part03Bytes  := by
  rfl

def part03Layout : List (BitVec 64 × Nat) :=
  [(0x20009882, 5), (0x20009887, 4), (0x2000988b, 2), (0x2000988d, 4), (0x20009891, 3), (0x20009894, 3), (0x20009897, 2), (0x20009899, 3), (0x2000989c, 3), (0x2000989f, 3), (0x200098a2, 3), (0x200098a5, 3), (0x200098a8, 3), (0x200098ab, 6), (0x200098b1, 3), (0x200098b4, 4), (0x200098b8, 3), (0x200098bb, 4), (0x200098bf, 3), (0x200098c2, 2), (0x200098c4, 3), (0x200098c7, 3), (0x200098ca, 3), (0x200098cd, 3), (0x200098d0, 3), (0x200098d3, 3), (0x200098d6, 3), (0x200098d9, 3), (0x200098dc, 3), (0x200098df, 2), (0x200098e1, 3), (0x200098e4, 2), (0x200098e6, 3), (0x200098e9, 3), (0x200098ec, 4), (0x200098f0, 3), (0x200098f3, 2), (0x200098f5, 3), (0x200098f8, 3), (0x200098fb, 5), (0x20009900, 4), (0x20009904, 2), (0x20009906, 4), (0x2000990a, 3), (0x2000990d, 3), (0x20009910, 3), (0x20009913, 3), (0x20009916, 3), (0x20009919, 3), (0x2000991c, 3), (0x2000991f, 3), (0x20009922, 3), (0x20009925, 4), (0x20009929, 3), (0x2000992c, 6), (0x20009932, 3), (0x20009935, 4), (0x20009939, 3), (0x2000993c, 3), (0x2000993f, 4), (0x20009943, 3), (0x20009946, 2), (0x20009948, 2), (0x2000994a, 3)]

theorem part03_layout [Bindings] : InstructionTrace.layout part03 = part03Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part03_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0x9882 203 = part03Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
