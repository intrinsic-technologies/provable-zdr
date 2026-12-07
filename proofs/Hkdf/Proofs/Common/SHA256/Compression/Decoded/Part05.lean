import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part05 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009a10 0x44 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a13 0x45 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x20009a16 0x41 0xc2 0x1e (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009a1a 0xda rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x20009a1c 0xc2 0xab1c5ed5 rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a22 0x44 0xdb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a25 0xc3 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009a28 0x44 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a2b 0x44 0xdd (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a2e 0xc5 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009a31 0xdd rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a33 0x44 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x20009a36 0x44 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a39 0x45 0xc2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009a3c 0x45 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x20009a3f 0x45 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009a42 0x41 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009a45 0x41 0xea (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009a48 0xd7 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009a4a 0xfb rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a4c 0xc3 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009a4f 0x41 0xd2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009a52 0xfa rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a54 0xc2 0x15 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009a57 0xda rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009a59 0xfb rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a5b 0xc3 0x7 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009a5e 0xd3 rfl) (by x86_local),
    CheckedInstruction.load (mov_r64_m64_effect_step 0x20009a60 0x48 (by simp [RexWPrefix]) 2 (.sib 4 none 0 (.d8 24)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x20009a65 5 (.base 2 (.d8 32)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (bswap_r32_effect_step 0x20009a68 5) (by x86_local),
    CheckedInstruction.store (store32_legacy_effect_step 0x20009a6a 5 (.sib 4 none 0 (.d8 96)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009a6e 0xfa rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_effect_step 0x20009a70 0xf2 rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009a72 0xe8 rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009a74 0xd0 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x20009a76 0xfa rfl) (by x86_local),
    CheckedInstruction.register (not_r32_effect_step 0x20009a78 0xd2 rfl rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_effect_step 0x20009a7a 0xca rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009a7c 0xd0 rfl) (by x86_local),
    CheckedInstruction.register (Lea32.lea_r32_legacy_effect_step 0x20009a7e 2 (.sib 3 (some 0) 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x20009a81 0xc2 0xd807aa98 rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a87 0x44 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a8a 0xc0 0x1e rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a8d 0x44 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a90 0xc3 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009a93 0xc3 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a95 0x44 0xd5 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009a98 0xc5 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009a9b 0xdd rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009a9d 0x44 0xdb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x20009aa0 0x44 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009aa3 0x44 0xd8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x20009aa6 0x44 0xc0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x20009aa9 0x44 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009aac 0xd8 rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009aae 0xe8 rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x20009ab0 0x41 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x20009ab3 0xd0 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009ab5 0x44 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009ab8 0xc2 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x20009abb 0x44 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x20009abe 0xc3 0x15 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x20009ac1 0xd3 rfl) (by x86_local)]

def part05Bytes : List UInt8 :=
  [0x44,0x1,0xd3,0x45,0x89,0xda,0x41,0xc1,0xc2,0x1e,0x1,0xda,0x81,0xc2,0xd5,0x5e,0x1c,0xab,0x44,0x89,0xdb,0xc1,0xc3,0x13,0x44,0x31,0xd3,0x44,0x89,0xdd,0xc1,0xc5,0xa,0x31,0xdd,0x44,0x89,0xc3,0x44,0x21,0xcb,0x45,0x89,0xc2,0x45,0x31,0xca,0x45,0x21,0xda,0x41,0x31,0xda,0x41,0x1,0xea,0x1,0xd7,0x89,0xfb,0xc1,0xc3,0x1a,0x41,0x1,0xd2,0x89,0xfa,0xc1,0xc2,0x15,0x31,0xda,0x89,0xfb,0xc1,0xc3,0x7,0x31,0xd3,0x48,0x8b,0x54,0x24,0x18,0x8b,0x6a,0x20,0xf,0xcd,0x89,0x6c,0x24,0x60,0x89,0xfa,0x21,0xf2,0x1,0xe8,0x1,0xd0,0x89,0xfa,0xf7,0xd2,0x21,0xca,0x1,0xd0,0x8d,0x14,0x3,0x81,0xc2,0x98,0xaa,0x7,0xd8,0x44,0x89,0xd0,0xc1,0xc0,0x1e,0x44,0x89,0xd3,0xc1,0xc3,0x13,0x31,0xc3,0x44,0x89,0xd5,0xc1,0xc5,0xa,0x31,0xdd,0x44,0x89,0xdb,0x44,0x21,0xc3,0x44,0x89,0xd8,0x44,0x31,0xc0,0x44,0x21,0xd0,0x31,0xd8,0x1,0xe8,0x41,0x1,0xd1,0x1,0xd0,0x44,0x89,0xca,0xc1,0xc2,0x1a,0x44,0x89,0xcb,0xc1,0xc3,0x15,0x31,0xd3]

set_option maxRecDepth 4096 in
theorem part05_bytes [Bindings] : part05.flatMap CheckedInstruction.bytes = part05Bytes  := by
  rfl

def part05Layout : List (BitVec 64 × Nat) :=
  [(0x20009a10, 3), (0x20009a13, 3), (0x20009a16, 4), (0x20009a1a, 2), (0x20009a1c, 6), (0x20009a22, 3), (0x20009a25, 3), (0x20009a28, 3), (0x20009a2b, 3), (0x20009a2e, 3), (0x20009a31, 2), (0x20009a33, 3), (0x20009a36, 3), (0x20009a39, 3), (0x20009a3c, 3), (0x20009a3f, 3), (0x20009a42, 3), (0x20009a45, 3), (0x20009a48, 2), (0x20009a4a, 2), (0x20009a4c, 3), (0x20009a4f, 3), (0x20009a52, 2), (0x20009a54, 3), (0x20009a57, 2), (0x20009a59, 2), (0x20009a5b, 3), (0x20009a5e, 2), (0x20009a60, 5), (0x20009a65, 3), (0x20009a68, 2), (0x20009a6a, 4), (0x20009a6e, 2), (0x20009a70, 2), (0x20009a72, 2), (0x20009a74, 2), (0x20009a76, 2), (0x20009a78, 2), (0x20009a7a, 2), (0x20009a7c, 2), (0x20009a7e, 3), (0x20009a81, 6), (0x20009a87, 3), (0x20009a8a, 3), (0x20009a8d, 3), (0x20009a90, 3), (0x20009a93, 2), (0x20009a95, 3), (0x20009a98, 3), (0x20009a9b, 2), (0x20009a9d, 3), (0x20009aa0, 3), (0x20009aa3, 3), (0x20009aa6, 3), (0x20009aa9, 3), (0x20009aac, 2), (0x20009aae, 2), (0x20009ab0, 3), (0x20009ab3, 2), (0x20009ab5, 3), (0x20009ab8, 3), (0x20009abb, 3), (0x20009abe, 3), (0x20009ac1, 2)]

theorem part05_layout [Bindings] : InstructionTrace.layout part05 = part05Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part05_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0x9a10 179 = part05Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
