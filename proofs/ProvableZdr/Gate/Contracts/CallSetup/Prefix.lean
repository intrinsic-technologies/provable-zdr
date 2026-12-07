import ProvableZdr.Gate.Contracts.CallSetup.Census
import X86Proofs.Instructions.Lea.Triple

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

inductive RegisterSource where
  | immediate (value : Nat)
  | stack (offset : Nat)
  | copy (src : Syntax.Reg)
  deriving DecidableEq

def RegisterSource.value (src : RegisterSource) (s : KernelState) : BitVec 64 :=
  match src with
  | .immediate n => BitVec.ofNat 64 n
  | .stack off => s.regValue .rsp + BitVec.ofNat 64 off
  | .copy r => s.regValue r

structure RegisterMove where
  pc : Nat
  size : Nat
  dst : BitVec 5
  src : RegisterSource
  deriving DecidableEq

/-- The register assignments immediately preceding all five P-256 CALLs. The
second public-key path computes its output pointer in R15 and then copies it to RCX. -/
def p256RegisterMoves : List RegisterMove := [
  ⟨0x401522,5,6,.immediate 1⟩, ⟨0x401527,6,8,.immediate 73⟩,
  ⟨0x40152d,8,7,.stack 0x140⟩, ⟨0x401535,3,2,.copy .r12⟩,
  ⟨0x401538,8,1,.stack 0x1e0⟩, ⟨0x401540,7,9,.immediate 0x301000⟩,
  ⟨0x4018f0,5,6,.immediate 1⟩, ⟨0x4018f5,6,8,.immediate 73⟩,
  ⟨0x4018fb,8,7,.stack 0xd0⟩, ⟨0x401903,8,2,.stack 0x140⟩,
  ⟨0x40190b,8,1,.stack 0x1e0⟩, ⟨0x401913,7,9,.immediate 0x301000⟩,
  ⟨0x401ed1,8,7,.stack 0xf8⟩, ⟨0x401ed9,8,2,.stack 0x160⟩,
  ⟨0x401ee1,8,1,.stack 0x1e0⟩, ⟨0x401ee9,5,6,.immediate 1⟩,
  ⟨0x401eee,6,8,.immediate 73⟩, ⟨0x401ef4,7,9,.immediate 0x301000⟩,
  ⟨0x40225e,8,7,.stack 0xf8⟩, ⟨0x402266,8,2,.stack 0x160⟩,
  ⟨0x40226e,8,1,.stack 0x1e0⟩, ⟨0x402276,5,6,.immediate 2⟩,
  ⟨0x40227b,6,8,.immediate 73⟩, ⟨0x402281,7,9,.immediate 0x301000⟩,
  ⟨0x40261d,5,7,.stack 0x20⟩, ⟨0x402622,8,2,.stack 0x160⟩,
  ⟨0x40262a,8,15,.stack 0x1e0⟩, ⟨0x402632,5,6,.immediate 1⟩,
  ⟨0x402637,6,8,.immediate 73⟩, ⟨0x40263d,3,1,.copy .r15⟩,
  ⟨0x402640,7,9,.immediate 0x301000⟩]

/-- Register-only instruction sequences at each of the six HKDF expand sites. -/
def expandRegisterMoves : List RegisterMove := [
  ⟨0x4035d1,8,7,.stack 0xd0⟩, ⟨0x4035d9,8,2,.stack 0x160⟩,
  ⟨0x4035e1,5,8,.stack 0x20⟩, ⟨0x4035e6,5,6,.immediate 32⟩,
  ⟨0x4035eb,5,1,.immediate 5⟩, ⟨0x4035f0,6,9,.immediate 32⟩,
  ⟨0x4043b0,8,7,.stack 0xd0⟩, ⟨0x4043b8,8,2,.stack 0x1e0⟩,
  ⟨0x4043c0,5,14,.stack 0x20⟩, ⟨0x4043c5,5,6,.immediate 32⟩,
  ⟨0x4043ca,5,1,.immediate 5⟩, ⟨0x4043cf,6,9,.immediate 16⟩,
  ⟨0x4043d5,3,8,.copy .r14⟩,
  ⟨0x404826,8,7,.stack 0xd0⟩, ⟨0x40482e,8,2,.stack 0x1e0⟩,
  ⟨0x404836,5,8,.stack 0x20⟩, ⟨0x40483b,5,6,.immediate 32⟩,
  ⟨0x404840,5,1,.immediate 5⟩, ⟨0x404845,6,9,.immediate 12⟩,
  ⟨0x4049f0,8,7,.stack 0xd0⟩, ⟨0x4049f8,8,2,.stack 0x1e0⟩,
  ⟨0x404a00,5,8,.stack 0x20⟩, ⟨0x404a05,5,6,.immediate 32⟩,
  ⟨0x404a0a,5,1,.immediate 5⟩, ⟨0x404a0f,6,9,.immediate 32⟩,
  ⟨0x404ef1,8,7,.stack 0x80⟩, ⟨0x404ef9,8,2,.stack 0x1e0⟩,
  ⟨0x404f01,8,8,.stack 0xf8⟩, ⟨0x404f09,5,6,.immediate 32⟩,
  ⟨0x404f0e,5,1,.immediate 5⟩, ⟨0x404f13,6,9,.immediate 16⟩,
  ⟨0x405191,8,7,.stack 0x80⟩, ⟨0x405199,8,2,.stack 0x1e0⟩,
  ⟨0x4051a1,8,8,.stack 0xf8⟩, ⟨0x4051a9,5,6,.immediate 32⟩,
  ⟨0x4051ae,5,1,.immediate 5⟩, ⟨0x4051b3,6,9,.immediate 16⟩]

def abiRegisterMoves := p256RegisterMoves ++ expandRegisterMoves

private def moveEffect (row : RegisterMove) (s : KernelState) : X86Proofs.Effect :=
  { rip := BitVec.ofNat 64 row.pc + BitVec.ofNat 64 row.size,
    writes := [⟨(Operand.reg row.dst : Operand 64), row.src.value s⟩] }

private def Certified (row : RegisterMove) : Prop := ∃ bytes : List UInt8,
  (∀ x ∈ codeRange (BitVec.ofNat 64 row.pc) bytes, x ∈ Img.code) ∧ refusalFree bytes = true ∧
  row.pc + bytes.length ≤ LinuxUserProofs.Memory.userLimit ∧
  ∀ i : StepInputs,
    StepEffectAt i.tsc i.pageFaultPresent (fun s => s.RIP = BitVec.ofNat 64 row.pc)
      (codeRange (BitVec.ofNat 64 row.pc) bytes) (moveEffect row) ∧
    StepExactAt i.tsc i.pageFaultPresent (fun s => s.RIP = BitVec.ofNat 64 row.pc)
      (codeRange (BitVec.ofNat 64 row.pc) bytes) (moveEffect row)

private theorem buildMove {row : RegisterMove} {bytes : List UInt8}
    (step : ∀ i : StepInputs, StepEffectAt i.tsc i.pageFaultPresent
      (fun s => s.RIP = BitVec.ofNat 64 row.pc) (codeRange (BitVec.ofNat 64 row.pc) bytes) (moveEffect row))
    (exactStep : ∀ i : StepInputs, StepExactAt i.tsc i.pageFaultPresent
      (fun s => s.RIP = BitVec.ofNat 64 row.pc) (codeRange (BitVec.ofNat 64 row.pc) bytes) (moveEffect row))
    (code : ∀ x ∈ codeRange (BitVec.ofNat 64 row.pc) bytes, x ∈ Img.code)
    (free : refusalFree bytes = true) (low : row.pc + bytes.length ≤ LinuxUserProofs.Memory.userLimit) :
    Certified row := ⟨bytes, code, free, low, fun i => ⟨step i, exactStep i⟩⟩

local macro "check_assignment " off:term ", " len:term ", " one:term ", " two:term : tactic =>
  `(tactic|
    (apply buildMove (fun i => StepEffectAt.of_model $one i.tsc i.pageFaultPresent)
       (fun i => StepExactAt.of_model $two i.tsc i.pageFaultPresent)
     · apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) $off $len
       all_goals decide +kernel
     · decide +kernel
     · decide +kernel))

private theorem certified_moves (row : RegisterMove) (member : row ∈ p256RegisterMoves) : Certified row := by
  simp only [p256RegisterMoves, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_assignment 0x1522, 5, (mov_r32_imm32_effect_step 0x401522 0xbe (by decide) 1),
      (mov_r32_imm32_effect_exact 0x401522 0xbe (by decide) 1)
  · check_assignment 0x1527, 6, (mov_r32_imm32_rex_effect_step 0x401527 0x41 0xb8 (by decide) (by decide) 73),
      (mov_r32_imm32_rex_effect_exact 0x401527 0x41 0xb8 (by decide) (by decide) 73)
  · check_assignment 0x152d, 8, (lea_r64_effect_step 0x40152d 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40152d 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide))
  · check_assignment 0x1535, 3, (mov_r64_r64_effect_step 0x401535 0x4c 0xe2 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x401535 0x4c 0xe2 (by decide) (by decide))
  · check_assignment 0x1538, 8, (lea_r64_effect_step 0x401538 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x401538 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x1540, 7, (mov_r64_imm32_effect_step 0x401540 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000),
      (mov_r64_imm32_effect_exact 0x401540 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000)
  · check_assignment 0x18f0, 5, (mov_r32_imm32_effect_step 0x4018f0 0xbe (by decide) 1),
      (mov_r32_imm32_effect_exact 0x4018f0 0xbe (by decide) 1)
  · check_assignment 0x18f5, 6, (mov_r32_imm32_rex_effect_step 0x4018f5 0x41 0xb8 (by decide) (by decide) 73),
      (mov_r32_imm32_rex_effect_exact 0x4018f5 0x41 0xb8 (by decide) (by decide) 73)
  · check_assignment 0x18fb, 8, (lea_r64_effect_step 0x4018fb 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4018fb 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide))
  · check_assignment 0x1903, 8, (lea_r64_effect_step 0x401903 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x401903 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x140)) (by decide) (by decide) (by decide))
  · check_assignment 0x190b, 8, (lea_r64_effect_step 0x40190b 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40190b 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x1913, 7, (mov_r64_imm32_effect_step 0x401913 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000),
      (mov_r64_imm32_effect_exact 0x401913 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000)
  · check_assignment 0x1ed1, 8, (lea_r64_effect_step 0x401ed1 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x401ed1 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide))
  · check_assignment 0x1ed9, 8, (lea_r64_effect_step 0x401ed9 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x401ed9 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))
  · check_assignment 0x1ee1, 8, (lea_r64_effect_step 0x401ee1 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x401ee1 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x1ee9, 5, (mov_r32_imm32_effect_step 0x401ee9 0xbe (by decide) 1),
      (mov_r32_imm32_effect_exact 0x401ee9 0xbe (by decide) 1)
  · check_assignment 0x1eee, 6, (mov_r32_imm32_rex_effect_step 0x401eee 0x41 0xb8 (by decide) (by decide) 73),
      (mov_r32_imm32_rex_effect_exact 0x401eee 0x41 0xb8 (by decide) (by decide) 73)
  · check_assignment 0x1ef4, 7, (mov_r64_imm32_effect_step 0x401ef4 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000),
      (mov_r64_imm32_effect_exact 0x401ef4 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000)
  · check_assignment 0x225e, 8, (lea_r64_effect_step 0x40225e 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40225e 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide))
  · check_assignment 0x2266, 8, (lea_r64_effect_step 0x402266 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x402266 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))
  · check_assignment 0x226e, 8, (lea_r64_effect_step 0x40226e 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40226e 0x48 (by decide) 1 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x2276, 5, (mov_r32_imm32_effect_step 0x402276 0xbe (by decide) 2),
      (mov_r32_imm32_effect_exact 0x402276 0xbe (by decide) 2)
  · check_assignment 0x227b, 6, (mov_r32_imm32_rex_effect_step 0x40227b 0x41 0xb8 (by decide) (by decide) 73),
      (mov_r32_imm32_rex_effect_exact 0x40227b 0x41 0xb8 (by decide) (by decide) 73)
  · check_assignment 0x2281, 7, (mov_r64_imm32_effect_step 0x402281 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000),
      (mov_r64_imm32_effect_exact 0x402281 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000)
  · check_assignment 0x261d, 5, (lea_r64_effect_step 0x40261d 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40261d 0x48 (by decide) 7 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))
  · check_assignment 0x2622, 8, (lea_r64_effect_step 0x402622 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x402622 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))
  · check_assignment 0x262a, 8, (lea_r64_effect_step 0x40262a 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40262a 0x4c (by decide) 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x2632, 5, (mov_r32_imm32_effect_step 0x402632 0xbe (by decide) 1),
      (mov_r32_imm32_effect_exact 0x402632 0xbe (by decide) 1)
  · check_assignment 0x2637, 6, (mov_r32_imm32_rex_effect_step 0x402637 0x41 0xb8 (by decide) (by decide) 73),
      (mov_r32_imm32_rex_effect_exact 0x402637 0x41 0xb8 (by decide) (by decide) 73)
  · check_assignment 0x263d, 3, (mov_r64_r64_effect_step 0x40263d 0x4c 0xf9 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x40263d 0x4c 0xf9 (by decide) (by decide))
  · check_assignment 0x2640, 7, (mov_r64_imm32_effect_step 0x402640 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000),
      (mov_r64_imm32_effect_exact 0x402640 0x49 0xc1 (by decide) (by decide) (by decide) 0x301000)

private theorem certified_expand (row : RegisterMove) (member : row ∈ expandRegisterMoves) : Certified row := by
  simp only [expandRegisterMoves, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · check_assignment 0x35d1, 8, (lea_r64_effect_step 0x4035d1 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4035d1 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide))
  · check_assignment 0x35d9, 8, (lea_r64_effect_step 0x4035d9 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4035d9 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide))
  · check_assignment 0x35e1, 5, (lea_r64_effect_step 0x4035e1 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4035e1 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))
  · check_assignment 0x35e6, 5, (mov_r32_imm32_effect_step 0x4035e6 0xbe (by decide) 0x20),
      (mov_r32_imm32_effect_exact 0x4035e6 0xbe (by decide) 0x20)
  · check_assignment 0x35eb, 5, (mov_r32_imm32_effect_step 0x4035eb 0xb9 (by decide) 0x5),
      (mov_r32_imm32_effect_exact 0x4035eb 0xb9 (by decide) 0x5)
  · check_assignment 0x35f0, 6, (mov_r32_imm32_rex_effect_step 0x4035f0 0x41 0xb9 (by decide) (by decide) 0x20),
      (mov_r32_imm32_rex_effect_exact 0x4035f0 0x41 0xb9 (by decide) (by decide) 0x20)
  · check_assignment 0x43b0, 8, (lea_r64_effect_step 0x4043b0 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4043b0 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide))
  · check_assignment 0x43b8, 8, (lea_r64_effect_step 0x4043b8 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4043b8 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x43c0, 5, (lea_r64_effect_step 0x4043c0 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4043c0 0x4c (by decide) 6 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))
  · check_assignment 0x43c5, 5, (mov_r32_imm32_effect_step 0x4043c5 0xbe (by decide) 0x20),
      (mov_r32_imm32_effect_exact 0x4043c5 0xbe (by decide) 0x20)
  · check_assignment 0x43ca, 5, (mov_r32_imm32_effect_step 0x4043ca 0xb9 (by decide) 0x5),
      (mov_r32_imm32_effect_exact 0x4043ca 0xb9 (by decide) 0x5)
  · check_assignment 0x43cf, 6, (mov_r32_imm32_rex_effect_step 0x4043cf 0x41 0xb9 (by decide) (by decide) 0x10),
      (mov_r32_imm32_rex_effect_exact 0x4043cf 0x41 0xb9 (by decide) (by decide) 0x10)
  · check_assignment 0x43d5, 3, (mov_r64_r64_effect_step 0x4043d5 0x4d 0xf0 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x4043d5 0x4d 0xf0 (by decide) (by decide))
  · check_assignment 0x4826, 8, (lea_r64_effect_step 0x404826 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x404826 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide))
  · check_assignment 0x482e, 8, (lea_r64_effect_step 0x40482e 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x40482e 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x4836, 5, (lea_r64_effect_step 0x404836 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x404836 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))
  · check_assignment 0x483b, 5, (mov_r32_imm32_effect_step 0x40483b 0xbe (by decide) 0x20),
      (mov_r32_imm32_effect_exact 0x40483b 0xbe (by decide) 0x20)
  · check_assignment 0x4840, 5, (mov_r32_imm32_effect_step 0x404840 0xb9 (by decide) 0x5),
      (mov_r32_imm32_effect_exact 0x404840 0xb9 (by decide) 0x5)
  · check_assignment 0x4845, 6, (mov_r32_imm32_rex_effect_step 0x404845 0x41 0xb9 (by decide) (by decide) 0xc),
      (mov_r32_imm32_rex_effect_exact 0x404845 0x41 0xb9 (by decide) (by decide) 0xc)
  · check_assignment 0x49f0, 8, (lea_r64_effect_step 0x4049f0 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4049f0 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0xd0)) (by decide) (by decide) (by decide))
  · check_assignment 0x49f8, 8, (lea_r64_effect_step 0x4049f8 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4049f8 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x4a00, 5, (lea_r64_effect_step 0x404a00 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x404a00 0x4c (by decide) 0 (.sib 4 none 0 (.d8 0x20)) (by decide) (by decide) (by decide))
  · check_assignment 0x4a05, 5, (mov_r32_imm32_effect_step 0x404a05 0xbe (by decide) 0x20),
      (mov_r32_imm32_effect_exact 0x404a05 0xbe (by decide) 0x20)
  · check_assignment 0x4a0a, 5, (mov_r32_imm32_effect_step 0x404a0a 0xb9 (by decide) 0x5),
      (mov_r32_imm32_effect_exact 0x404a0a 0xb9 (by decide) 0x5)
  · check_assignment 0x4a0f, 6, (mov_r32_imm32_rex_effect_step 0x404a0f 0x41 0xb9 (by decide) (by decide) 0x20),
      (mov_r32_imm32_rex_effect_exact 0x404a0f 0x41 0xb9 (by decide) (by decide) 0x20)
  · check_assignment 0x4ef1, 8, (lea_r64_effect_step 0x404ef1 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x404ef1 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide))
  · check_assignment 0x4ef9, 8, (lea_r64_effect_step 0x404ef9 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x404ef9 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x4f01, 8, (lea_r64_effect_step 0x404f01 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x404f01 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide))
  · check_assignment 0x4f09, 5, (mov_r32_imm32_effect_step 0x404f09 0xbe (by decide) 0x20),
      (mov_r32_imm32_effect_exact 0x404f09 0xbe (by decide) 0x20)
  · check_assignment 0x4f0e, 5, (mov_r32_imm32_effect_step 0x404f0e 0xb9 (by decide) 0x5),
      (mov_r32_imm32_effect_exact 0x404f0e 0xb9 (by decide) 0x5)
  · check_assignment 0x4f13, 6, (mov_r32_imm32_rex_effect_step 0x404f13 0x41 0xb9 (by decide) (by decide) 0x10),
      (mov_r32_imm32_rex_effect_exact 0x404f13 0x41 0xb9 (by decide) (by decide) 0x10)
  · check_assignment 0x5191, 8, (lea_r64_effect_step 0x405191 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x405191 0x48 (by decide) 7 (.sib 4 none 0 (.d32 0x80)) (by decide) (by decide) (by decide))
  · check_assignment 0x5199, 8, (lea_r64_effect_step 0x405199 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x405199 0x48 (by decide) 2 (.sib 4 none 0 (.d32 0x1e0)) (by decide) (by decide) (by decide))
  · check_assignment 0x51a1, 8, (lea_r64_effect_step 0x4051a1 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide)),
      (lea_r64_effect_exact 0x4051a1 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0xf8)) (by decide) (by decide) (by decide))
  · check_assignment 0x51a9, 5, (mov_r32_imm32_effect_step 0x4051a9 0xbe (by decide) 0x20),
      (mov_r32_imm32_effect_exact 0x4051a9 0xbe (by decide) 0x20)
  · check_assignment 0x51ae, 5, (mov_r32_imm32_effect_step 0x4051ae 0xb9 (by decide) 0x5),
      (mov_r32_imm32_effect_exact 0x4051ae 0xb9 (by decide) 0x5)
  · check_assignment 0x51b3, 6, (mov_r32_imm32_rex_effect_step 0x4051b3 0x41 0xb9 (by decide) (by decide) 0x10),
      (mov_r32_imm32_rex_effect_exact 0x4051b3 0x41 0xb9 (by decide) (by decide) 0x10)

/-- The actual Linux instruction at any register-setting site, including its
fallthrough, new register value, preserved GPRs, DF and external state. -/
theorem register_step {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (row : RegisterMove) (member : row ∈ abiRegisterMoves) (pc : s.RIP.toNat = row.pc) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = BitVec.add (n := 64) s.RIP (BitVec.ofNat 64 row.size) ∧
      u.GPR[gprIndex row.dst] = row.src.value s ∧ u.external = s.external ∧
      (∀ n : BitVec 5, n ≠ row.dst → u.GPR[gprIndex n] = s.GPR[gprIndex n]) ∧ u.RFLAGS.DF = s.RFLAGS.DF := by
  have limits : ∀ x ∈ abiRegisterMoves, 0x400000 ≤ x.pc ∧ x.pc < 0x407000 ∧ x.pc ∉ ReleasePC.repeatString := by
    decide +kernel
  have certified : Certified row := (List.mem_append.mp member).elim (certified_moves row) (certified_expand row)
  obtain ⟨bytes, code, free, low, run⟩ := certified
  obtain ⟨ref, user, _⟩ := m.user active
  obtain ⟨lo, hi, ordinary⟩ := limits row member
  rw [← pc] at lo hi ordinary low
  have ready := (m.gateAt active lo hi).ready ordinary i
  have ip : s.RIP = BitVec.ofNat 64 row.pc := by rw [← pc]; simp
  have fetch := m.fetch active code
  have actual := fetch
  rw [← ip] at actual
  have safe := refusal_of_codeAt s bytes free (fun j bound => (actual _ (mem_codeRange _ _ j bound)).2) low
  obtain ⟨u, ran, _, holds, kernel⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (run i).1 (run i).2 fetch ip safe
  have value : row.src.value (attemptState s i.bits) = row.src.value s := by cases row.src <;> rfl
  refine ⟨u, ran, by rw [ip]; exact holds.rip, holds.writes.trans value, kernel, ?_, ?_⟩
  · intro n ne
    exact holds.agrees.agree (.reg n) (by change Component.reg n ∉ [.reg row.dst, .rip]; simpa using ne) rfl
  · exact holds.agrees.agree .df (by change Component.df ∉ [.reg row.dst, .rip]; simp) rfl

end ProvableZdr.Gate.Proof.CallSetup
