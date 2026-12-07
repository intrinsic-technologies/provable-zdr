import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part49 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb42 0x45 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000bb45 0xd3 rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_effect_step 0x2000bb47 0xcb rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bb49 0x41 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb4c 0x41 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000bb4f 0x45 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb52 0x41 0xdb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bb55 0x45 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bb58 0x41 0xf8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bb5b 0x41 0xfb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000bb5e 0xeb rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000bb60 0xef rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bb62 0xc7 0xf rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bb65 0x41 0xe9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000bb68 0x41 0xc1 0xd (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb6c 0x41 0xf9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x2000bb6f 0xeb 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb72 0x44 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bb75 0x44 0xc7 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bb78 0xc7 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.load (mov_r32_m32_effect_step 0x2000bb7b 0x44 (by simp [RexNoWPrefix]) 4 (.sib 4 none 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bb7f 0x41 0xdc (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bb82 0x45 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000bb85 0x41 0xc1 0x15 (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb89 0x41 0xf9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bb8c 0x44 0xc7 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bb8f 0xc7 0x7 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb92 0x44 0xcf (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bb95 0x41 0xf1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb98 0x41 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000bb9b 0x45 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bb9e 0x41 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bba1 0x45 0xe5 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bba4 0x45 0xcd (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bba7 0x44 0xef (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x2000bbaa 0xc7 0x90befffa rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbb0 0x45 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000bbb3 0x41 0xc1 0x1e (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbb7 0x44 0xdb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bbba 0xc3 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bbbd 0x44 0xcb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbc0 0x45 0xde (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_rex_effect_step 0x2000bbc3 0x41 0xc6 0xa (by simp [RexNoWPrefix]) rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bbc7 0x41 0xde (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbca 0x44 0xd3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_effect_step 0x2000bbcd 0xd3 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbcf 0x45 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bbd2 0x41 0xd1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000bbd5 0x45 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000bbd8 0x41 0xd9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bbdb 0x45 0xf1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000bbde 0xf9 rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000bbe0 0x41 0xf9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbe3 0x44 0xfd (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbe6 0x44 0xff (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bbe9 0xc7 0xf rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000bbec 0x44 0xfb (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bbef 0xc3 0xd rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000bbf2 0xfb rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x2000bbf4 0xed 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000bbf7 0xdd rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000bbf9 0xcf rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000bbfb 0xc7 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.load (mov_r32_m32_effect_step 0x2000bbfe 0x44 (by simp [RexNoWPrefix]) 7 (.sib 4 none 0 (.d8 4)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _)]

def part49Bytes : List UInt8 :=
  [0x45,0x31,0xd9,0x89,0xd3,0x21,0xcb,0x41,0x89,0xd3,0x41,0x31,0xcb,0x45,0x21,0xd3,0x41,0x31,0xdb,0x45,0x1,0xcb,0x41,0x1,0xf8,0x41,0x1,0xfb,0x89,0xeb,0x89,0xef,0xc1,0xc7,0xf,0x41,0x89,0xe9,0x41,0xc1,0xc1,0xd,0x41,0x31,0xf9,0xc1,0xeb,0xa,0x44,0x31,0xcb,0x44,0x89,0xc7,0xc1,0xc7,0x1a,0x44,0x8b,0x24,0x24,0x41,0x1,0xdc,0x45,0x89,0xc1,0x41,0xc1,0xc1,0x15,0x41,0x31,0xf9,0x44,0x89,0xc7,0xc1,0xc7,0x7,0x44,0x31,0xcf,0x41,0x89,0xf1,0x41,0x31,0xc1,0x45,0x21,0xc1,0x41,0x31,0xc1,0x45,0x1,0xe5,0x45,0x1,0xcd,0x44,0x1,0xef,0x81,0xc7,0xfa,0xff,0xbe,0x90,0x45,0x89,0xd9,0x41,0xc1,0xc1,0x1e,0x44,0x89,0xdb,0xc1,0xc3,0x13,0x44,0x31,0xcb,0x45,0x89,0xde,0x41,0xc1,0xc6,0xa,0x41,0x31,0xde,0x44,0x89,0xd3,0x21,0xd3,0x45,0x89,0xd1,0x41,0x31,0xd1,0x45,0x21,0xd9,0x41,0x31,0xd9,0x45,0x1,0xf1,0x1,0xf9,0x41,0x1,0xf9,0x44,0x89,0xfd,0x44,0x89,0xff,0xc1,0xc7,0xf,0x44,0x89,0xfb,0xc1,0xc3,0xd,0x31,0xfb,0xc1,0xed,0xa,0x31,0xdd,0x89,0xcf,0xc1,0xc7,0x1a,0x44,0x8b,0x7c,0x24,0x4]

set_option maxRecDepth 4096 in
theorem part49_bytes [Bindings] : part49.flatMap CheckedInstruction.bytes = part49Bytes  := by
  rfl

def part49Layout : List (BitVec 64 × Nat) :=
  [(0x2000bb42, 3), (0x2000bb45, 2), (0x2000bb47, 2), (0x2000bb49, 3), (0x2000bb4c, 3), (0x2000bb4f, 3), (0x2000bb52, 3), (0x2000bb55, 3), (0x2000bb58, 3), (0x2000bb5b, 3), (0x2000bb5e, 2), (0x2000bb60, 2), (0x2000bb62, 3), (0x2000bb65, 3), (0x2000bb68, 4), (0x2000bb6c, 3), (0x2000bb6f, 3), (0x2000bb72, 3), (0x2000bb75, 3), (0x2000bb78, 3), (0x2000bb7b, 4), (0x2000bb7f, 3), (0x2000bb82, 3), (0x2000bb85, 4), (0x2000bb89, 3), (0x2000bb8c, 3), (0x2000bb8f, 3), (0x2000bb92, 3), (0x2000bb95, 3), (0x2000bb98, 3), (0x2000bb9b, 3), (0x2000bb9e, 3), (0x2000bba1, 3), (0x2000bba4, 3), (0x2000bba7, 3), (0x2000bbaa, 6), (0x2000bbb0, 3), (0x2000bbb3, 4), (0x2000bbb7, 3), (0x2000bbba, 3), (0x2000bbbd, 3), (0x2000bbc0, 3), (0x2000bbc3, 4), (0x2000bbc7, 3), (0x2000bbca, 3), (0x2000bbcd, 2), (0x2000bbcf, 3), (0x2000bbd2, 3), (0x2000bbd5, 3), (0x2000bbd8, 3), (0x2000bbdb, 3), (0x2000bbde, 2), (0x2000bbe0, 3), (0x2000bbe3, 3), (0x2000bbe6, 3), (0x2000bbe9, 3), (0x2000bbec, 3), (0x2000bbef, 3), (0x2000bbf2, 2), (0x2000bbf4, 3), (0x2000bbf7, 2), (0x2000bbf9, 2), (0x2000bbfb, 3), (0x2000bbfe, 5)]

theorem part49_layout [Bindings] : InstructionTrace.layout part49 = part49Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part49_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0xbb42 193 = part49Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
