import ProvableZdr.Gate.Contracts.CallSetup.AssignmentRule
import ProvableZdr.Gate.Contracts.CallSetup.ExtractSites

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- The assignments after the final descriptor store at each extract site. -/
def extractRows : ExtractSite → List AssignmentRule
  | .eae => [
    gate_assignment 0x4034cc, 5, .rdi, .stack 0x20,
      (lea_r64_effect_step _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4034d1, 8, .rdx, .stack 0x160,
      (lea_r64_effect_step _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4034d9, 8, .r14, .stack 0x140,
      (lea_r64_effect_step _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4034e1, 5, .rsi, .immediate 4,
      (mov_r32_imm32_effect_step _ 0xbe (by decide) 4),
      (mov_r32_imm32_effect_exact _ 0xbe (by decide) 4),
    gate_assignment 0x4034e6, 2, .rcx, .immediate 0,
      (xor_r32_r32_effect_step _ 0xc9 (by decide)),
      (xor_r32_r32_effect_exact _ 0xc9 (by decide)),
    gate_assignment 0x4034e8, 3, .r8, .immediate 0,
      (xor_r32_r32_rex_effect_step _ 0x45 0xc0 (by decide) (by decide)),
      (xor_r32_r32_rex_effect_exact _ 0x45 0xc0 (by decide) (by decide)),
    gate_assignment 0x4034eb, 3, .r9, .copy .r14,
      (mov_r64_r64_effect_step _ 0x4d 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact _ 0x4d 0xf1 (by decide) (by decide))]
  | .pskId => [
    gate_assignment 0x403f8d, 5, .rdi, .stack 0x20,
      (lea_r64_effect_step _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
    gate_assignment 0x403f92, 8, .rdx, .stack 0x1e0,
      (lea_r64_effect_step _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
    gate_assignment 0x403f9a, 8, .r9, .stack 0x140,
      (lea_r64_effect_step _ 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    gate_assignment 0x403fa2, 5, .rsi, .immediate 4,
      (mov_r32_imm32_effect_step _ 0xbe (by decide) 4),
      (mov_r32_imm32_effect_exact _ 0xbe (by decide) 4),
    gate_assignment 0x403fa7, 2, .rcx, .immediate 0,
      (xor_r32_r32_effect_step _ 0xc9 (by decide)),
      (xor_r32_r32_effect_exact _ 0xc9 (by decide)),
    gate_assignment 0x403fa9, 3, .r8, .immediate 0,
      (xor_r32_r32_rex_effect_step _ 0x45 0xc0 (by decide) (by decide)),
      (xor_r32_r32_rex_effect_exact _ 0x45 0xc0 (by decide) (by decide))]
  | .infoHash => [
    gate_assignment 0x40411e, 5, .rdi, .stack 0x20,
      (lea_r64_effect_step _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
    gate_assignment 0x404123, 8, .rdx, .stack 0x1e0,
      (lea_r64_effect_step _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
    gate_assignment 0x40412b, 8, .r9, .stack 0x140,
      (lea_r64_effect_step _ 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x4c (by decide) 1 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    gate_assignment 0x404133, 5, .rsi, .immediate 4,
      (mov_r32_imm32_effect_step _ 0xbe (by decide) 4),
      (mov_r32_imm32_effect_exact _ 0xbe (by decide) 4),
    gate_assignment 0x404138, 2, .rcx, .immediate 0,
      (xor_r32_r32_effect_step _ 0xc9 (by decide)),
      (xor_r32_r32_effect_exact _ 0xc9 (by decide)),
    gate_assignment 0x40413a, 3, .r8, .immediate 0,
      (xor_r32_r32_rex_effect_step _ 0x45 0xc0 (by decide) (by decide)),
      (xor_r32_r32_rex_effect_exact _ 0x45 0xc0 (by decide) (by decide))]
  | .secret => [
    gate_assignment 0x4042af, 5, .rdi, .stack 0x20,
      (lea_r64_effect_step _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4042b4, 8, .rdx, .stack 0x1e0,
      (lea_r64_effect_step _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4042bc, 5, .rcx, .stack 0x48,
      (lea_r64_effect_step _ 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x48 (by decide) 1 (.sib 4 none 0 (.d8 0x48)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4042c1, 8, .r14, .stack 0x140,
      (lea_r64_effect_step _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact _ 0x4c (by decide) 6 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
    gate_assignment 0x4042c9, 5, .rsi, .immediate 4,
      (mov_r32_imm32_effect_step _ 0xbe (by decide) 4),
      (mov_r32_imm32_effect_exact _ 0xbe (by decide) 4),
    gate_assignment 0x4042ce, 6, .r8, .immediate 32,
      (mov_r32_imm32_rex_effect_step _ 0x41 0xb8 (by decide) (by decide) 32),
      (mov_r32_imm32_rex_effect_exact _ 0x41 0xb8 (by decide) (by decide) 32),
    gate_assignment 0x4042d4, 3, .r9, .copy .r14,
      (mov_r64_r64_effect_step _ 0x4d 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact _ 0x4d 0xf1 (by decide) (by decide))]

end ProvableZdr.Gate.Proof.CallSetup
