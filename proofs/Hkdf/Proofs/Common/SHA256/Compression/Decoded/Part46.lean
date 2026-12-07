import Hkdf.Proofs.Common.Machine.Code
import Hkdf.Proofs.Common.SHA256.Compression.Layout
import Hkdf.Proofs.Common.SHA256.Compression.Bswap32
import Hkdf.Proofs.Common.SHA256.Compression.MemoryAlu

set_option autoImplicit false

namespace Hkdf.Proofs.Common.SHA256.Compression.Decoded

open X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Instructions

def part46 [Bindings] : List CheckedInstruction :=
  [
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000b909 0x44 0xd2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b90c 0xda rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000b90e 0x45 0xf0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000b911 0x41 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b914 0xf2 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b916 0xc2 0x1e rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000b919 0x44 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x2000b91c 0xc1 0x682e6ff3 rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b922 0xf7 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b924 0xc7 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b927 0xd7 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b929 0xf2 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b92b 0xc2 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b92e 0xfa rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b930 0xc7 rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000b932 0x44 0xef (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b935 0x41 0xc0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000b938 0x45 0xe8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000b93b 0x41 0xf0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000b93e 0x41 0xf8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000b941 0x41 0xd0 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000b944 0x41 0xc9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b947 0xea rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b949 0xc2 0xf rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_rex_effect_step 0x2000b94c 0x41 0xc8 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b94f 0xe9 rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b951 0xc1 0xd rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b954 0xd1 rfl) (by x86_local),
    CheckedInstruction.store (add_m32_r32_effect_step 0x2000b956 5 (.sib 4 none 0 (.d8 4)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b95a 0xea rfl) (by x86_local),
    CheckedInstruction.register (shr_r32_imm8_effect_step 0x2000b95c 0xea 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b95f 0xca rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b961 0x44 0xc9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b964 0xc1 0x1a rfl rfl) (by x86_local),
    CheckedInstruction.load (LegacyLoad.mov_r32_m32_legacy_effect_step 0x2000b967 5 (.sib 4 none 0 (.d8 104)) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local) (fun _ _ h => AddrMode.addr_obs h _ _),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000b96b 0xd5 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b96d 0x44 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b970 0xc2 0x15 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b973 0xca rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b975 0x44 0xc9 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b978 0xc1 0x7 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b97b 0xd1 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b97d 0x44 0xd2 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000b980 0x44 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000b983 0x44 0xca (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_rex_effect_step 0x2000b986 0x44 0xda (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000b989 0xeb rfl) (by x86_local),
    CheckedInstruction.register (add_r32_r32_effect_step 0x2000b98b 0xd3 rfl) (by x86_local),
    CheckedInstruction.register (Lea32.lea_r32_legacy_effect_step 0x2000b98d 2 (.sib 1 (some 3) 0 .none) (by simp [AddrMode.Valid, regLow]) rfl rfl) (by x86_local),
    CheckedInstruction.register (add_r32_imm32_effect_step 0x2000b990 0xc2 0x748f82ee rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b996 0x44 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b999 0xc1 0x1e rfl rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b99c 0x44 0xc7 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b99f 0xc7 0x13 rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b9a2 0xcf rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_rex_effect_step 0x2000b9a4 0x44 0xc3 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (rol_r32_imm8_effect_step 0x2000b9a7 0xc3 0xa rfl rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b9aa 0xfb rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b9ac 0xf7 rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_effect_step 0x2000b9ae 0xc7 rfl) (by x86_local),
    CheckedInstruction.register (mov_r32_r32_effect_step 0x2000b9b0 0xf1 rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b9b2 0xc1 rfl) (by x86_local),
    CheckedInstruction.register (and_r32_r32_rex_effect_step 0x2000b9b4 0x44 0xc1 (by simp [RexNoWPrefix]) rfl) (by x86_local),
    CheckedInstruction.register (xor_r32_r32_effect_step 0x2000b9b7 0xf9 rfl) (by x86_local)]

def part46Bytes : List UInt8 :=
  [0x44,0x21,0xd2,0x31,0xda,0x45,0x1,0xf0,0x41,0x1,0xd0,0x89,0xf2,0xc1,0xc2,0x1e,0x44,0x1,0xc1,0x81,0xc1,0xf3,0x6f,0x2e,0x68,0x89,0xf7,0xc1,0xc7,0x13,0x31,0xd7,0x89,0xf2,0xc1,0xc2,0xa,0x31,0xfa,0x89,0xc7,0x44,0x21,0xef,0x41,0x89,0xc0,0x45,0x31,0xe8,0x41,0x21,0xf0,0x41,0x31,0xf8,0x41,0x1,0xd0,0x41,0x1,0xc9,0x89,0xea,0xc1,0xc2,0xf,0x41,0x1,0xc8,0x89,0xe9,0xc1,0xc1,0xd,0x31,0xd1,0x1,0x6c,0x24,0x4,0x89,0xea,0xc1,0xea,0xa,0x31,0xca,0x44,0x89,0xc9,0xc1,0xc1,0x1a,0x8b,0x6c,0x24,0x68,0x1,0xd5,0x44,0x89,0xca,0xc1,0xc2,0x15,0x31,0xca,0x44,0x89,0xc9,0xc1,0xc1,0x7,0x31,0xd1,0x44,0x89,0xd2,0x44,0x31,0xda,0x44,0x21,0xca,0x44,0x31,0xda,0x1,0xeb,0x1,0xd3,0x8d,0x14,0x19,0x81,0xc2,0xee,0x82,0x8f,0x74,0x44,0x89,0xc1,0xc1,0xc1,0x1e,0x44,0x89,0xc7,0xc1,0xc7,0x13,0x31,0xcf,0x44,0x89,0xc3,0xc1,0xc3,0xa,0x31,0xfb,0x89,0xf7,0x21,0xc7,0x89,0xf1,0x31,0xc1,0x44,0x21,0xc1,0x31,0xf9]

set_option maxRecDepth 4096 in
theorem part46_bytes [Bindings] : part46.flatMap CheckedInstruction.bytes = part46Bytes  := by
  rfl

def part46Layout : List (BitVec 64 × Nat) :=
  [(0x2000b909, 3), (0x2000b90c, 2), (0x2000b90e, 3), (0x2000b911, 3), (0x2000b914, 2), (0x2000b916, 3), (0x2000b919, 3), (0x2000b91c, 6), (0x2000b922, 2), (0x2000b924, 3), (0x2000b927, 2), (0x2000b929, 2), (0x2000b92b, 3), (0x2000b92e, 2), (0x2000b930, 2), (0x2000b932, 3), (0x2000b935, 3), (0x2000b938, 3), (0x2000b93b, 3), (0x2000b93e, 3), (0x2000b941, 3), (0x2000b944, 3), (0x2000b947, 2), (0x2000b949, 3), (0x2000b94c, 3), (0x2000b94f, 2), (0x2000b951, 3), (0x2000b954, 2), (0x2000b956, 4), (0x2000b95a, 2), (0x2000b95c, 3), (0x2000b95f, 2), (0x2000b961, 3), (0x2000b964, 3), (0x2000b967, 4), (0x2000b96b, 2), (0x2000b96d, 3), (0x2000b970, 3), (0x2000b973, 2), (0x2000b975, 3), (0x2000b978, 3), (0x2000b97b, 2), (0x2000b97d, 3), (0x2000b980, 3), (0x2000b983, 3), (0x2000b986, 3), (0x2000b989, 2), (0x2000b98b, 2), (0x2000b98d, 3), (0x2000b990, 6), (0x2000b996, 3), (0x2000b999, 3), (0x2000b99c, 3), (0x2000b99f, 3), (0x2000b9a2, 2), (0x2000b9a4, 3), (0x2000b9a7, 3), (0x2000b9aa, 2), (0x2000b9ac, 2), (0x2000b9ae, 2), (0x2000b9b0, 2), (0x2000b9b2, 2), (0x2000b9b4, 3), (0x2000b9b7, 2)]

theorem part46_layout [Bindings] : InstructionTrace.layout part46 = part46Layout := by
  rfl

set_option maxRecDepth 4096 in
theorem part46_source : Hkdf.Spec.Program.Extracted.textBytes.toListFrom 0xb909 176 = part46Bytes := by
  rfl

end Hkdf.Proofs.Common.SHA256.Compression.Decoded
