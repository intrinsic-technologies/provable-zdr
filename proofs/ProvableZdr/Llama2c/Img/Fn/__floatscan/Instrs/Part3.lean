/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import ProvableZdr.Llama2c.Img.Fn.__floatscan
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.__floatscan

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_48836B0801 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0x6B, 0x08, 0x01] (ForAllInputs (DataRmwPre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 5)) 8)) (subMImm8Effect p 5 64 (.base 3 (.d8 0x8)) 0x1)
      [.gpr 3] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0x6B, 0x08, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (sub_m64_imm8_effect_step_data p 0x48 (by kernel_decide) (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (sub_m64_imm8_effect_exact_data p 0x48 (by kernel_decide) (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subMImm8Effect64_footprint p 5 (.base 3 (.d8 0x8)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))

private theorem spec_488B4308 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x43, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x43, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4883E803 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xE8, 0x03] (fun s => s.RIP = p) (subR64Imm8Effect p 0 0x3)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE8, 0x03]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xe8 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xe8 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 0 0x3).facts pre_rip)

private theorem spec_48894308 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x43, 0x08] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movM64R64Effect p 0 (.base 3 (.d8 0x8)))
      [.gpr 0, .gpr 3] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x43, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4883E801 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xE8, 0x01] (fun s => s.RIP = p) (subR64Imm8Effect p 0 0x1)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE8, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xe8 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 0 0x1).facts pre_rip)

private theorem spec_4883E802 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xE8, 0x02] (fun s => s.RIP = p) (subR64Imm8Effect p 0 0x2)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE8, 0x02]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xe8 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xe8 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 0 0x2).facts pre_rip)

private theorem spec_4889DF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDF] (fun s => s.RIP = p) (movR64R64Effect p 7 3)
      [.gpr 3] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 3).facts pre_rip)

private theorem spec_0F95C0 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x95, 0xC0] (fun s => s.RIP = p) (atFlags (condHolds 5) (setccR8Effect p 3 0))
      [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x95, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_effect_step p 5 0xc0 (by kernel_decide) (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_effect_exact p 5 0xc0 (by kernel_decide) (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((setccR8Effect_footprint p 3 0 5).facts pre_rip)

private theorem spec_4883BBC000000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s (p + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect p 8 64 (.base 3 (.d32 0xc0)) 0x0)
      [.gpr 3] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_imm8_effect_step_data p 0x48 (by kernel_decide) (.base 3 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_imm8_effect_exact_data p 0x48 (by kernel_decide) (.base 3 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpMImm8Effect64_footprint p 8 (.base 3 (.d32 0xc0)) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_85ED (p : BitVec 64) :
    EngineSpec p [0x85, 0xED] (fun s => s.RIP = p) (testR32R32Effect p 2 5 5)
      [.gpr 5, .gpr 5] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xED]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step p 0xed (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact p 0xed (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 2 5 5).facts pre_rip)

private theorem spec_893424 (p : BitVec 64) :
    EngineSpec p [0x89, 0x34, 0x24] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect p 6 (.sib 4 none 0 .none))
      [.gpr 6, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x34, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32LowEffect_footprint p 6 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_8B3424 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x34, 0x24] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect p 6 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x34, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 6 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 6 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_483B83B8000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s (p + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect p 0 (.base 3 (.d32 0xb8)))
      [.gpr 0, .gpr 3] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d32 0xb8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64M64Effect_footprint p 0 (.base 3 (.d32 0xb8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488D5001 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x50, 0x01] (fun s => s.RIP = p) (leaR64Effect p 2 (.base 0 (.d8 0x1)))
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x50, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 2 (.base 0 (.d8 0x1))).facts pre_rip)

private theorem spec_48895308 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x53, 0x08] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movM64R64Effect p 2 (.base 3 (.d8 0x8)))
      [.gpr 2, .gpr 3] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x53, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 2 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 2 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 2 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_0FB600 (p : BitVec 64) :
    EngineSpec p [0x0F, 0xB6, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 0 .none) s (p + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect p 3 0 (.base 0 .none))
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB6, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data p 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data p 0 (.base 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movzxR32M8Effect_footprint p 3 0 (.base 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_31F6 (p : BitVec 64) :
    EngineSpec p [0x31, 0xF6] (fun s => s.RIP = p) (xorR32R32Effect p 2 6 6)
      [] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 6).facts pre_rip)

private theorem spec_BE01000000 (p : BitVec 64) :
    EngineSpec p [0xBE, 0x01, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (movR32Imm32Effect p 5 6 0x1)
      [] [] [.reg 6, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBE, 0x01, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step p 0xbe (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact p 0xbe (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32Imm32Effect_footprint p 5 6 0x1).facts pre_rip)

noncomputable def t_b52 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(2, 2), (3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] 58⟩ ⟨.local 53, RegMap.args [(2, 2), (3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] 58⟩))

theorem last_b52 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(2, 2), (3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] (place___floatscan.pc code 160)
      [0x0F, 0x88, 0x3C, 0xFF, 0xFF, 0xFF] (t_b52 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x88, 0x3C, 0xFF, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 160) 8 0xffffff3c))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 160) 8 0xffffff3c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 30) (fall := place___floatscan.blockAddr code 53) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b53_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 161) (ForAllInputs (DataRmwPre (π.pc code 161) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 161) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 161) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b53_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 53)) (place___floatscan.pc code 161)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (o_b53_0 place___floatscan)
      rmap%[(2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 162) := by
  have f0 := (spec_48836B0801 (place___floatscan.pc code 161)).facts
  have r0 := (spec_48836B0801 (place___floatscan.pc code 161)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 162) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b53_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 162) (movR64M64Effect (π.pc code 162) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 162) (ForAllInputs (DataLoadPre (π.pc code 162) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 162) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 162) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b53_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 162)
      [0x48, 0x8B, 0x43, 0x08] (o_b53_1 place___floatscan)
      rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 163) := by
  have f1 := (spec_488B4308 (place___floatscan.pc code 162)).facts
  have r1 := (spec_488B4308 (place___floatscan.pc code 162)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 163) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b53_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 163) (cmpR64Imm8Effect (π.pc code 163) 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (cmpR64Imm8Effect (π.pc code 163) 2 0x4) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b53_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 163)
      [0x48, 0x83, 0xFA, 0x04] (o_b53_2 place___floatscan)
      rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)] (place___floatscan.pc code 164) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 163) (fun s => s.RIP = (place___floatscan.pc code 163)) (cmpR64Imm8Effect (place___floatscan.pc code 163) 2 0x4)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 163) 2 0x4).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xFA, 0x04]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 163) 0x48 0xfa 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 163) 0x48 0xfa 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 164) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b53 (_π : Placement) : Body LinuxUser.KernelData 60 :=
  .letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 56, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)] 61⟩ ⟨.local 54, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)] 61⟩))

theorem last_b53 (cm blockCode : CodeMap) :
    InstrLast (n := 60) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)] (place___floatscan.pc code 164)
      [0x74, 0x23] (t_b53 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x23])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 164) 4 0x23))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 164) 4 0x23))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 60) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 56) (fall := place___floatscan.blockAddr code 54) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b54_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 165) (leaR64Effect (π.pc code 165) 1 (.base 2 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (leaR64Effect (π.pc code 165) 1 (.base 2 (.d8 0xfe))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b54_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 54)) (place___floatscan.pc code 165)
      [0x48, 0x8D, 0x4A, 0xFE] (o_b54_0 place___floatscan)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 166) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 165) (fun s => s.RIP = (place___floatscan.pc code 165)) (leaR64Effect (place___floatscan.pc code 165) 1 (.base 2 (.d8 0xfe)))
      [.gpr 2] [] [.reg 1, .rip] :=
    ((leaR64Effect_footprint (place___floatscan.pc code 165) 1 (.base 2 (.d8 0xfe))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x4A, 0xFE]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___floatscan.pc code 165) 0x48 (by kernel_decide) 1 (.base 2 (.d8 0xfe)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___floatscan.pc code 165) 0x48 (by kernel_decide) 1 (.base 2 (.d8 0xfe)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 166) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b54_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 166) (cmpR64Imm8Effect (π.pc code 166) 2 0x5) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (cmpR64Imm8Effect (π.pc code 166) 2 0x5) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b54_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 166)
      [0x48, 0x83, 0xFA, 0x05] (o_b54_1 place___floatscan)
      rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)] (place___floatscan.pc code 167) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 166) (fun s => s.RIP = (place___floatscan.pc code 166)) (cmpR64Imm8Effect (place___floatscan.pc code 166) 2 0x5)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 166) 2 0x5).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xFA, 0x05]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 166) 0x48 0xfa 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 166) 0x48 0xfa 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 167) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b54 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 57, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)] 60⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)] 60⟩))

theorem last_b54 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)] (place___floatscan.pc code 167)
      [0x74, 0x26] (t_b54 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x26])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 167) 4 0x26))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 167) 4 0x26))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 57) (fall := place___floatscan.blockAddr code 55) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b55_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 168) (leaR64Effect (π.pc code 168) 2 (.base 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (leaR64Effect (π.pc code 168) 2 (.base 0 (.d8 0xfc))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b55_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 55)) (place___floatscan.pc code 168)
      [0x48, 0x8D, 0x50, 0xFC] (o_b55_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 169) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 168) (fun s => s.RIP = (place___floatscan.pc code 168)) (leaR64Effect (place___floatscan.pc code 168) 2 (.base 0 (.d8 0xfc)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place___floatscan.pc code 168) 2 (.base 0 (.d8 0xfc))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x50, 0xFC]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___floatscan.pc code 168) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___floatscan.pc code 168) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0xfc)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 169) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b55_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 169) (subR64Imm8Effect (π.pc code 169) 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (subR64Imm8Effect (π.pc code 169) 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b55_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 169)
      [0x48, 0x83, 0xE8, 0x03] (o_b55_1 place___floatscan)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 170) := by
  have f1 := (spec_4883E803 (place___floatscan.pc code 169)).facts
  have r1 := (spec_4883E803 (place___floatscan.pc code 169)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 170) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b55_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 170) (cmpR64Imm8Effect (π.pc code 170) 1 0x4) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (cmpR64Imm8Effect (π.pc code 170) 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b55_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 170)
      [0x48, 0x83, 0xF9, 0x04] (o_b55_2 place___floatscan)
      rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] (place___floatscan.pc code 171) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 170) (fun s => s.RIP = (place___floatscan.pc code 170)) (cmpR64Imm8Effect (place___floatscan.pc code 170) 1 0x4)
      [.gpr 1] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 170) 1 0x4).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF9, 0x04]) f2
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 170) 0x48 0xf9 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 170) 0x48 0xf9 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 171) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b55_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 171) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 171) 4 0 2)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[57, 55, 59]
    (.letOp (n := 62) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 171) 4 0 2)) (Reg.operands [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 55, 59]
    (.nil))

theorem instr_b55_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] (place___floatscan.pc code 171)
      [0x48, 0x0F, 0x45, 0xC2] (o_b55_3 place___floatscan)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] (place___floatscan.pc code 172) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 171) (fun s => s.RIP = (place___floatscan.pc code 171)) (atFlags (condHolds 5) (cmovR64R64Effect (place___floatscan.pc code 171) 4 0 2))
      [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 0, .rip] :=
    ((cmovR64R64Effect_footprint (place___floatscan.pc code 171) 4 0 2 5).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x0F, 0x45, 0xC2]) f3
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place___floatscan.pc code 171) 5 0x48 (by kernel_decide) 0xc2 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place___floatscan.pc code 171) 5 0x48 (by kernel_decide) 0xc2 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 172) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b55_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 64 :=
  .letOp (n := 63) (.exec (π.pc code 172) (ForAllInputs (DataStorePre (π.pc code 172) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 172) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 172) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.nil)

theorem instr_b55_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] (place___floatscan.pc code 172)
      [0x48, 0x89, 0x43, 0x08] (o_b55_4 place___floatscan)
      rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] (place___floatscan.pc code 173) := by
  have f4 := (spec_48894308 (place___floatscan.pc code 172)).facts
  have r4 := (spec_48894308 (place___floatscan.pc code 172)).run cm blockCode
  exact InstrStepOn.ofInside (n := 63) (InstrInsideOn.exec (n := 63) (ρ' := rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 173) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b55 (_π : Placement) : Body LinuxUser.KernelData 64 :=
  .terminate (.br ⟨.local 30, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] 64⟩)

theorem last_b55 (cm blockCode : CodeMap) :
    InstrLast (n := 64) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] (place___floatscan.pc code 173)
      [0xE9, 0x0A, 0xFF, 0xFF, 0xFF] (t_b55 place___floatscan) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x0A, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 173) 0xffffff0a (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 173) 0xffffff0a (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 64) r5 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 30) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b56_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 174) (subR64Imm8Effect (π.pc code 174) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (subR64Imm8Effect (π.pc code 174) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b56_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 56)) (place___floatscan.pc code 174)
      [0x48, 0x83, 0xE8, 0x01] (o_b56_0 place___floatscan)
      rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 175) := by
  have f0 := (spec_4883E801 (place___floatscan.pc code 174)).facts
  have r0 := (spec_4883E801 (place___floatscan.pc code 174)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 175) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b56_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 175) (ForAllInputs (DataStorePre (π.pc code 175) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 175) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 175) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b56_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 175)
      [0x48, 0x89, 0x43, 0x08] (o_b56_1 place___floatscan)
      rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 176) := by
  have f1 := (spec_48894308 (place___floatscan.pc code 175)).facts
  have r1 := (spec_48894308 (place___floatscan.pc code 175)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 176) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b56 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 30, RegMap.args [(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 58⟩)

theorem last_b56 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 176)
      [0xE9, 0xFD, 0xFE, 0xFF, 0xFF] (t_b56 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xFD, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 176) 0xfffffefd (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 176) 0xfffffefd (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 30) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b57_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 177) (subR64Imm8Effect (π.pc code 177) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (subR64Imm8Effect (π.pc code 177) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b57_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 57)) (place___floatscan.pc code 177)
      [0x48, 0x83, 0xE8, 0x02] (o_b57_0 place___floatscan)
      rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 178) := by
  have f0 := (spec_4883E802 (place___floatscan.pc code 177)).facts
  have r0 := (spec_4883E802 (place___floatscan.pc code 177)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 178) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b57_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 178) (ForAllInputs (DataStorePre (π.pc code 178) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 178) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 178) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b57_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 178)
      [0x48, 0x89, 0x43, 0x08] (o_b57_1 place___floatscan)
      rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 179) := by
  have f1 := (spec_48894308 (place___floatscan.pc code 178)).facts
  have r1 := (spec_48894308 (place___floatscan.pc code 178)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)]) (p' := place___floatscan.pc code 179) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b57 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 30, RegMap.args [(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 58⟩)

theorem last_b57 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] (place___floatscan.pc code 179)
      [0xE9, 0xF0, 0xFE, 0xFF, 0xFF] (t_b57 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xF0, 0xFE, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 179) 0xfffffef0 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 179) 0xfffffef0 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 30) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b58_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 180) (movR64R64Effect (π.pc code 180) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (movR64R64Effect (π.pc code 180) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b58_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 58)) (place___floatscan.pc code 180)
      [0x48, 0x89, 0xDF] (o_b58_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 181) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 180)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 180)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 181) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b58 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 181) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 182)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 181) (ForAllInputs (DataPushPre (π.pc code 181))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 182)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 182⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 59, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b58 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 181)
      [0xE8, 0xF3, 0x07, 0x00, 0x00] (t_b58 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 181) (ForAllInputs (DataPushPre (place___floatscan.pc code 181))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 182))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 181) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 182)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xF3, 0x07, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 181) 0x7f3 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 181) 0x7f3 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b59 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 208, RegMap.args (entryMap (live 59)) 55⟩)

theorem last_b59 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 59)) (place___floatscan.pc code 182)
      [0xE9, 0x90, 0x06, 0x00, 0x00] (t_b59 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x90, 0x06, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 182) 0x690 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 182) 0x690 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 208) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b60_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 183) (movR64R64Effect (π.pc code 183) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (movR64R64Effect (π.pc code 183) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b60_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 60)) (place___floatscan.pc code 183)
      [0x48, 0x89, 0xDF] (o_b60_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 184) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 183)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 183)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 184) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b60 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 184) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 185)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 184) (ForAllInputs (DataPushPre (π.pc code 184))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 185)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 185⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 61, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b60 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 184)
      [0xE8, 0xE6, 0x07, 0x00, 0x00] (t_b60 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 184) (ForAllInputs (DataPushPre (place___floatscan.pc code 184))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 185))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 184) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 185)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xE6, 0x07, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 184) 0x7e6 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 184) 0x7e6 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b61 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 211, RegMap.args (entryMap (live 61)) 55⟩)

theorem last_b61 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 61)) (place___floatscan.pc code 185)
      [0xE9, 0xAB, 0x06, 0x00, 0x00] (t_b61 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xAB, 0x06, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 185) 0x6ab (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 185) 0x6ab (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 211) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b62_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 186) (movR64R64Effect (π.pc code 186) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movR64R64Effect (π.pc code 186) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b62_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 62)) (place___floatscan.pc code 186)
      [0x48, 0x89, 0xDF] (o_b62_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 187) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 186)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 186)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 187) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b62 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 187) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 188)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 187) (ForAllInputs (DataPushPre (π.pc code 187))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 188)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 188⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 63, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b62 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 187)
      [0xE8, 0xD9, 0x07, 0x00, 0x00] (t_b62 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 187) (ForAllInputs (DataPushPre (place___floatscan.pc code 187))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 188))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 187) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 188)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xD9, 0x07, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 187) 0x7d9 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 187) 0x7d9 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b63_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 188) (cmpR32Imm8Effect (π.pc code 188) 3 0 0x28) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (cmpR32Imm8Effect (π.pc code 188) 3 0 0x28) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b63_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 63)) (place___floatscan.pc code 188)
      [0x83, 0xF8, 0x28] (o_b63_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 189) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 188) (fun s => s.RIP = (place___floatscan.pc code 188)) (cmpR32Imm8Effect (place___floatscan.pc code 188) 3 0 0x28)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 188) 3 0 0x28).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x28]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___floatscan.pc code 188) 0xf8 0x28 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___floatscan.pc code 188) 0xf8 0x28 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 189) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b63_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 189) (atFlags (condHolds 5) (setccR8Effect (π.pc code 189) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 189) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[0, 55]
    (.nil))

theorem instr_b63_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 189)
      [0x0F, 0x95, 0xC0] (o_b63_1 place___floatscan)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 190) := by
  have f1 := (spec_0F95C0 (place___floatscan.pc code 189)).facts
  have r1 := (spec_0F95C0 (place___floatscan.pc code 189)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 190) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b63 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .terminate (.br ⟨.local 214, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)

theorem last_b63 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 190)
      [0xE9, 0xC3, 0x06, 0x00, 0x00] (t_b63 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xC3, 0x06, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 190) 0x6c3 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 190) 0x6c3 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 59) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 214) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b64_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 191) (cmpMImm8Effect (π.pc code 191) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 191) (ForAllInputs (DataLoadPre (π.pc code 191) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 191) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 191) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b64_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 64)) (place___floatscan.pc code 191)
      [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b64_0 place___floatscan)
      rmap%[(3, 3), (20, 55)] (place___floatscan.pc code 192) := by
  have f0 := (spec_4883BBC000000000 (place___floatscan.pc code 191)).facts
  have r0 := (spec_4883BBC000000000 (place___floatscan.pc code 191)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (20, 55)]) (p' := place___floatscan.pc code 192) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b64 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(3, 3), (20, 55)] 58⟩ ⟨.local 65, RegMap.args [(3, 3), (20, 55)] 58⟩))

theorem last_b64 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (20, 55)] (place___floatscan.pc code 192)
      [0x78, 0x05] (t_b64 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x05])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 192) 8 0x5))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 192) 8 0x5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 66) (fall := place___floatscan.blockAddr code 65) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b65 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 193) (ForAllInputs (DataRmwPre (π.pc code 193) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 193) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 193) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 66, RegMap.args [(3, 3)] 56⟩))

theorem last_b65 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 65)) (place___floatscan.pc code 193)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (t_b65 place___floatscan) := by
  have f0 := (spec_48836B0801 (place___floatscan.pc code 193)).facts
  have r0 := (spec_48836B0801 (place___floatscan.pc code 193)).run cm blockCode
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(3, 3)]) (p' := (place___floatscan.pc code 194)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def t_b66 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 194)

theorem last_b66 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 66)) (place___floatscan.pc code 194)
      [0xD9, 0x05, 0xF0, 0x5B, 0x00, 0x00] (t_b66 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b67_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 195) (movR64R64Effect (π.pc code 195) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (movR64R64Effect (π.pc code 195) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b67_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 67)) (place___floatscan.pc code 195)
      [0x48, 0x89, 0xDF] (o_b67_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 196) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 195)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 195)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 196) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b67 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 196) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 197)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 196) (ForAllInputs (DataPushPre (π.pc code 196))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 197)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 197⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 68, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b67 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 196)
      [0xE8, 0xAC, 0x07, 0x00, 0x00] (t_b67 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 196) (ForAllInputs (DataPushPre (place___floatscan.pc code 196))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 197))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 196) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 197)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xAC, 0x07, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 196) 0x7ac (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 196) 0x7ac (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b68 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 217, RegMap.args (entryMap (live 68)) 55⟩)

theorem last_b68 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 68)) (place___floatscan.pc code 197)
      [0xE9, 0xC6, 0x06, 0x00, 0x00] (t_b68 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xC6, 0x06, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 197) 0x6c6 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 197) 0x6c6 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 217) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b69_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 57) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))))

theorem instr_b69_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 69)) (place___floatscan.pc code 198)
      [0x83, 0xF8, 0x2F] (o_b69_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 199) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 198) (fun s => s.RIP = (place___floatscan.pc code 198)) (cmpR32Imm8Effect (place___floatscan.pc code 198) 3 0 0x2f)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 198) 3 0 0x2f).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x2F]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___floatscan.pc code 198) 0xf8 0x2f (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___floatscan.pc code 198) 0xf8 0x2f (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 199) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b69 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 220, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b69 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 199)
      [0x0F, 0x8F, 0xE6, 0x06, 0x00, 0x00] (t_b69 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xE6, 0x06, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 199) 15 0x6e6))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 199) 15 0x6e6))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 220) (fall := place___floatscan.blockAddr code 70) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b70_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 200) (cmpR32Imm8Effect (π.pc code 200) 3 0 0x29) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (cmpR32Imm8Effect (π.pc code 200) 3 0 0x29) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b70_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 70)) (place___floatscan.pc code 200)
      [0x83, 0xF8, 0x29] (o_b70_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 201) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 200) (fun s => s.RIP = (place___floatscan.pc code 200)) (cmpR32Imm8Effect (place___floatscan.pc code 200) 3 0 0x29)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 200) 3 0 0x29).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xF8, 0x29]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___floatscan.pc code 200) 0xf8 0x29 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___floatscan.pc code 200) 0xf8 0x29 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 201) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b70 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b70 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 201)
      [0x74, 0xDA] (t_b70 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0xDA])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 201) 4 0xda))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 201) 4 0xda))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 66) (fall := place___floatscan.blockAddr code 71) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b71_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 202) (cmpMImm8Effect (π.pc code 202) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 202) (ForAllInputs (DataLoadPre (π.pc code 202) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 202) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 202) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b71_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 71)) (place___floatscan.pc code 202)
      [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b71_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 203) := by
  have f0 := (spec_4883BBC000000000 (place___floatscan.pc code 202)).facts
  have r0 := (spec_4883BBC000000000 (place___floatscan.pc code 202)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 203) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b71 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b71 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 203)
      [0x78, 0x1E] (t_b71 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x1E])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 203) 8 0x1e))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 203) 8 0x1e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 75) (fall := place___floatscan.blockAddr code 72) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b72_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 204) (ForAllInputs (DataRmwPre (π.pc code 204) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 204) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 204) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b72_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 72)) (place___floatscan.pc code 204)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (o_b72_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 205) := by
  have f0 := (spec_48836B0801 (place___floatscan.pc code 204)).facts
  have r0 := (spec_48836B0801 (place___floatscan.pc code 204)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 205) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b72_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 205) (testR32R32Effect (π.pc code 205) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 57) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (testR32R32Effect (π.pc code 205) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.nil))

theorem instr_b72_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 205)
      [0x85, 0xED] (o_b72_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 206) := by
  have f1 := (spec_85ED (place___floatscan.pc code 205)).facts
  have r1 := (spec_85ED (place___floatscan.pc code 205)).run cm blockCode
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 206) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b72 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 226, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 73, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩))

theorem last_b72 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 206)
      [0x0F, 0x84, 0xF5, 0x06, 0x00, 0x00] (t_b72 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xF5, 0x06, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 206) 4 0x6f5))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 206) 4 0x6f5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 58) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 226) (fall := place___floatscan.blockAddr code 73) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b73_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 207) (testR8Imm8Effect (π.pc code 207) 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (testR8Imm8Effect (π.pc code 207) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b73_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 73)) (place___floatscan.pc code 207)
      [0x41, 0xF6, 0xC4, 0x01] (o_b73_0 place___floatscan)
      rmap%[(3, 3), (12, 12), (19, 55)] (place___floatscan.pc code 208) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 207) (fun s => s.RIP = (place___floatscan.pc code 207)) (testR8Imm8Effect (place___floatscan.pc code 207) 12 0x1)
      [.gpr 12] [] [.flags, .rip] :=
    ((testR8Imm8Effect_footprint (place___floatscan.pc code 207) 12 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF6, 0xC4, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r8_imm8_effect_step (place___floatscan.pc code 207) 0x41 0xc4 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_imm8_effect_exact (place___floatscan.pc code 207) 0x41 0xc4 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (12, 12), (19, 55)]) (p' := place___floatscan.pc code 208) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b73 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 78, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩ ⟨.local 74, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩))

theorem last_b73 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (12, 12), (19, 55)] (place___floatscan.pc code 208)
      [0x74, 0x39] (t_b73 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x39])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 208) 4 0x39))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 208) 4 0x39))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 78) (fall := place___floatscan.blockAddr code 74) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b74_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 209) (ForAllInputs (DataRmwPre (π.pc code 209) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 209) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 209) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b74_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 74)) (place___floatscan.pc code 209)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (o_b74_0 place___floatscan)
      rmap%[(3, 3), (12, 12)] (place___floatscan.pc code 210) := by
  have f0 := (spec_48836B0801 (place___floatscan.pc code 209)).facts
  have r0 := (spec_48836B0801 (place___floatscan.pc code 209)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(3, 3), (12, 12)]) (p' := place___floatscan.pc code 210) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b74_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 210) (subR64Imm8Effect (π.pc code 210) 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (subR64Imm8Effect (π.pc code 210) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b74_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(3, 3), (12, 12)] (place___floatscan.pc code 210)
      [0x49, 0x83, 0xEC, 0x01] (o_b74_1 place___floatscan)
      rmap%[(3, 3), (12, 56)] (place___floatscan.pc code 211) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 210) (fun s => s.RIP = (place___floatscan.pc code 210)) (subR64Imm8Effect (place___floatscan.pc code 210) 12 0x1)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___floatscan.pc code 210) 12 0x1).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEC, 0x01]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___floatscan.pc code 210) 0x49 0xec 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___floatscan.pc code 210) 0x49 0xec 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(3, 3), (12, 56)]) (p' := place___floatscan.pc code 211) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b74 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 78, RegMap.args [(3, 3), (12, 56)] 58⟩)

theorem last_b74 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (12, 56)] (place___floatscan.pc code 211)
      [0xEB, 0x2E] (t_b74 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x2E])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 211) 0x2e (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 211) 0x2e (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 78) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b75_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 212) (testR32R32Effect (π.pc code 212) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (testR32R32Effect (π.pc code 212) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.nil))

theorem instr_b75_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 75)) (place___floatscan.pc code 212)
      [0x85, 0xED] (o_b75_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 213) := by
  have f0 := (spec_85ED (place___floatscan.pc code 212)).facts
  have r0 := (spec_85ED (place___floatscan.pc code 212)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 213) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b75 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b75 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 213)
      [0x75, 0xAE] (t_b75 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xAE])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 213) 5 0xae))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 213) 5 0xae))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 66) (fall := place___floatscan.blockAddr code 76) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b76 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 226, RegMap.args (entryMap (live 76)) 55⟩)

theorem last_b76 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 76)) (place___floatscan.pc code 214)
      [0xE9, 0xDB, 0x06, 0x00, 0x00] (t_b76 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xDB, 0x06, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 214) 0x6db (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 214) 0x6db (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 226) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b77_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 215) (ForAllInputs (DataRmwPre (π.pc code 215) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 215) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 215) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b77_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 77)) (place___floatscan.pc code 215)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (o_b77_0 place___floatscan)
      rmap%[(3, 3), (12, 12)] (place___floatscan.pc code 216) := by
  have f0 := (spec_48836B0801 (place___floatscan.pc code 215)).facts
  have r0 := (spec_48836B0801 (place___floatscan.pc code 215)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(3, 3), (12, 12)]) (p' := place___floatscan.pc code 216) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b77_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 58 :=
  .letOp (n := 56) (.out (π.pc code 216) (subR64Imm8Effect (π.pc code 216) 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (subR64Imm8Effect (π.pc code 216) 12 0x2) (Reg.operands [.gpr 12] [])) #v[12]
    (.nil))

theorem instr_b77_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(3, 3), (12, 12)] (place___floatscan.pc code 216)
      [0x49, 0x83, 0xEC, 0x02] (o_b77_1 place___floatscan)
      rmap%[(3, 3), (12, 56)] (place___floatscan.pc code 217) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 216) (fun s => s.RIP = (place___floatscan.pc code 216)) (subR64Imm8Effect (place___floatscan.pc code 216) 12 0x2)
      [.gpr 12] [] [.reg 12, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___floatscan.pc code 216) 12 0x2).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x83, 0xEC, 0x02]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___floatscan.pc code 216) 0x49 0xec 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___floatscan.pc code 216) 0x49 0xec 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 56) (InstrInsideOn.out (n := 56) f1 (.reg (.gpr 12)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(3, 3), (12, 56)]) (p' := place___floatscan.pc code 217) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b77 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.exec (π.pc code 217) (ForAllInputs (DataRmwPre (π.pc code 217) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 217) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 217) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 78, RegMap.args [(3, 3), (12, 56)] 59⟩))

theorem last_b77 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (12, 56)] (place___floatscan.pc code 217)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (t_b77 place___floatscan) := by
  have f2 := (spec_48836B0801 (place___floatscan.pc code 217)).facts
  have r2 := (spec_48836B0801 (place___floatscan.pc code 217)).run cm blockCode
  exact InstrLast.ofInside (n := 58) (InstrLastInside.exec (n := 58) (ρ' := rmap%[(3, 3), (12, 56)]) (p' := (place___floatscan.pc code 218)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 59) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b78_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 218) (testR64R64Effect (π.pc code 218) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (testR64R64Effect (π.pc code 218) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.nil))

theorem instr_b78_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 78)) (place___floatscan.pc code 218)
      [0x4D, 0x85, 0xE4] (o_b78_0 place___floatscan)
      rmap%[(3, 3), (12, 12), (19, 55)] (place___floatscan.pc code 219) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 218) (fun s => s.RIP = (place___floatscan.pc code 218)) (testR64R64Effect (place___floatscan.pc code 218) 12 12)
      [.gpr 12, .gpr 12] [] [.flags, .rip] :=
    ((testR64R64Effect_footprint (place___floatscan.pc code 218) 12 12).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x85, 0xE4]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step (place___floatscan.pc code 218) 0x4d 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact (place___floatscan.pc code 218) 0x4d 0xe4 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (12, 12), (19, 55)]) (p' := place___floatscan.pc code 219) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b78 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 77, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩ ⟨.local 79, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩))

theorem last_b78 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (12, 12), (19, 55)] (place___floatscan.pc code 219)
      [0x75, 0xED] (t_b78 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xED])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 219) 5 0xed))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 219) 5 0xed))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 77) (fall := place___floatscan.blockAddr code 79) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b79 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 66, RegMap.args (entryMap (live 79)) 55⟩)

theorem last_b79 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 79)) (place___floatscan.pc code 220)
      [0xE9, 0x7A, 0xFF, 0xFF, 0xFF] (t_b79 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x7A, 0xFF, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 220) 0xffffff7a (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 220) 0xffffff7a (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 66) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b80_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 221) (movR64R64Effect (π.pc code 221) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR64R64Effect (π.pc code 221) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b80_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 80)) (place___floatscan.pc code 221)
      [0x48, 0x89, 0xDF] (o_b80_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 222) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 221)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 221)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 222) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b80_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 222) (ForAllInputs (DataStorePre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 222) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 222) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.nil)

theorem instr_b80_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 222)
      [0x89, 0x34, 0x24] (o_b80_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 223) := by
  have f1 := (spec_893424 (place___floatscan.pc code 222)).facts
  have r1 := (spec_893424 (place___floatscan.pc code 222)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 223) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b80 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 223) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 224)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 223) (ForAllInputs (DataPushPre (π.pc code 223))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 224)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 224⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 81, kept := #v[], arity := rfl, guard := some (Fin.last 60) }))))

theorem last_b80 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 223)
      [0xE8, 0x2E, 0x07, 0x00, 0x00] (t_b80 place___floatscan) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 223) (ForAllInputs (DataPushPre (place___floatscan.pc code 223))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 224))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 223) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 224)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x2E, 0x07, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 223) 0x72e (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 223) 0x72e (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 60) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b81_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 224) (movR32M32LowEffect (π.pc code 224) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 224) (ForAllInputs (DataLoadPre (π.pc code 224) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 224) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 224) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b81_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 81)) (place___floatscan.pc code 224)
      [0x8B, 0x34, 0x24] (o_b81_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 225) := by
  have f0 := (spec_8B3424 (place___floatscan.pc code 224)).facts
  have r0 := (spec_8B3424 (place___floatscan.pc code 224)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 225) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b81 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 201, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b81 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 225)
      [0xE9, 0x63, 0x05, 0x00, 0x00] (t_b81 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x63, 0x05, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 225) 0x563 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 225) 0x563 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 201) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b82_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 226) (movR64M64Effect (π.pc code 226) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 226) (ForAllInputs (DataLoadPre (π.pc code 226) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 226) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 226) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b82_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 82)) (place___floatscan.pc code 226)
      [0x48, 0x8B, 0x43, 0x08] (o_b82_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 227) := by
  have f0 := (spec_488B4308 (place___floatscan.pc code 226)).facts
  have r0 := (spec_488B4308 (place___floatscan.pc code 226)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 227) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b82_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 227) (cmpR64M64Effect (π.pc code 227) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 227) (ForAllInputs (DataLoadPre (π.pc code 227) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 227) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 227) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil))

theorem instr_b82_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 227)
      [0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00] (o_b82_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 228) := by
  have f1 := (spec_483B83B8000000 (place___floatscan.pc code 227)).facts
  have r1 := (spec_483B83B8000000 (place___floatscan.pc code 227)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 228) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b82 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 85, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 83, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b82 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 228)
      [0x74, 0x0F] (t_b82 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x0F])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 228) 4 0xf))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 228) 4 0xf))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 85) (fall := place___floatscan.blockAddr code 83) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b83_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 229) (leaR64Effect (π.pc code 229) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (leaR64Effect (π.pc code 229) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b83_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 83)) (place___floatscan.pc code 229)
      [0x48, 0x8D, 0x50, 0x01] (o_b83_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 230) := by
  have f0 := (spec_488D5001 (place___floatscan.pc code 229)).facts
  have r0 := (spec_488D5001 (place___floatscan.pc code 229)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 230) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b83_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 230) (ForAllInputs (DataStorePre (π.pc code 230) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 230) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 230) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b83_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 230)
      [0x48, 0x89, 0x53, 0x08] (o_b83_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 231) := by
  have f1 := (spec_48895308 (place___floatscan.pc code 230)).facts
  have r1 := (spec_48895308 (place___floatscan.pc code 230)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 231) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b83 (π : Placement) : Body LinuxUser.KernelData 58 :=
  .letOp (n := 58) (.out (π.pc code 231) (movzxR32M8Effect (π.pc code 231) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 231) (ForAllInputs (DataLoadPre (π.pc code 231) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 231) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 231) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 84, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩)))

theorem last_b83 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 231)
      [0x0F, 0xB6, 0x00] (t_b83 place___floatscan) := by
  have f2 := (spec_0FB600 (place___floatscan.pc code 231)).facts
  have r2 := (spec_0FB600 (place___floatscan.pc code 231)).run cm blockCode
  refine InstrLast.ofInside (n := 58) (InstrLastInside.out (n := 58) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___floatscan.pc code 232)) f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b84_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 232) (xorR32R32Effect (π.pc code 232) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (xorR32R32Effect (π.pc code 232) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b84_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 84)) (place___floatscan.pc code 232)
      [0x31, 0xF6] (o_b84_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 233) := by
  have f0 := (spec_31F6 (place___floatscan.pc code 232)).facts
  have r0 := (spec_31F6 (place___floatscan.pc code 232)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 233) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b84 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)

theorem last_b84 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 233)
      [0xEB, 0x17] (t_b84 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x17])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 233) 0x17 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 233) 0x17 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 89) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b85_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 234) (movR64R64Effect (π.pc code 234) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (movR64R64Effect (π.pc code 234) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b85_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 85)) (place___floatscan.pc code 234)
      [0x48, 0x89, 0xDF] (o_b85_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 235) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 234)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 234)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 235) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b85 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 235) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 236)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 235) (ForAllInputs (DataPushPre (π.pc code 235))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 236)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 236⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 86, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b85 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 235)
      [0xE8, 0x02, 0x07, 0x00, 0x00] (t_b85 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 235) (ForAllInputs (DataPushPre (place___floatscan.pc code 235))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 236))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 235) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 236)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x02, 0x07, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 235) 0x702 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 235) 0x702 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b86 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 84, RegMap.args (entryMap (live 86)) 55⟩)

theorem last_b86 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 86)) (place___floatscan.pc code 236)
      [0xEB, 0xF2] (t_b86 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0xF2])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 236) 0xf2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 236) 0xf2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 84) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b87_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 237) (movR64R64Effect (π.pc code 237) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (movR64R64Effect (π.pc code 237) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b87_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 87)) (place___floatscan.pc code 237)
      [0x48, 0x89, 0xDF] (o_b87_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 238) := by
  have f0 := (spec_4889DF (place___floatscan.pc code 237)).facts
  have r0 := (spec_4889DF (place___floatscan.pc code 237)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 238) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b87 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 238) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 239)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 238) (ForAllInputs (DataPushPre (π.pc code 238))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 239)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 239⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 88, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))

theorem last_b87 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 238)
      [0xE8, 0xF8, 0x06, 0x00, 0x00] (t_b87 place___floatscan) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 238) (ForAllInputs (DataPushPre (place___floatscan.pc code 238))) (callEffect (fun _ => (place___floatscan.sym "__shgetc")) (place___floatscan.pc code 239))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 238) (place___floatscan.sym "__shgetc") (place___floatscan.pc code 239)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xF8, 0x06, 0x00, 0x00]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 238) 0x6f8 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 238) 0x6f8 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shgetc") f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 59) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b88 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 239) (movR32Imm32Effect (π.pc code 239) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR32Imm32Effect (π.pc code 239) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

theorem last_b88 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 88)) (place___floatscan.pc code 239)
      [0xBE, 0x01, 0x00, 0x00, 0x00] (t_b88 place___floatscan) := by
  have f0 := (spec_BE01000000 (place___floatscan.pc code 239)).facts
  have r0 := (spec_BE01000000 (place___floatscan.pc code 239)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___floatscan.pc code 240)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

end ProvableZdr.Llama2c.Img.Fn.__floatscan
