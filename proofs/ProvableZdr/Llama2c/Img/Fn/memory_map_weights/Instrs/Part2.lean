/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.memory_map_weights
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.memory_map_weights

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4889DF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDF] (fun s => s.RIP = p) (movR64R64Effect p 7 3)
      [.gpr 3] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 3).facts pre_rip)

private theorem spec_0FAFF0 (p : BitVec 64) :
    EngineSpec p [0x0F, 0xAF, 0xF0] (fun s => s.RIP = p) (imulR32R32Effect p 3 6 0)
      [.gpr 6, .gpr 0] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xAF, 0xF0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_effect_step p 0xf0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_effect_exact p 0xf0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((imulR32R32Effect_footprint p 3 6 0).facts pre_rip)

private theorem spec_4889C7 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xC7] (fun s => s.RIP = p) (movR64R64Effect p 7 0)
      [.gpr 0] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC7]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 0).facts pre_rip)

private theorem spec_89F0 (p : BitVec 64) :
    EngineSpec p [0x89, 0xF0] (fun s => s.RIP = p) (movR32R32Effect p 2 0 6)
      [.gpr 6] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step p 0xf0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact p 0xf0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 2 0 6).facts pre_rip)

private theorem spec_4C89F1 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x89, 0xF1] (fun s => s.RIP = p) (movR64R64Effect p 1 14)
      [.gpr 14] [] [.reg 1, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xF1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x4c 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x4c 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 1 14).facts pre_rip)

private theorem spec_99 (p : BitVec 64) :
    EngineSpec p [0x99] (fun s => s.RIP = p) (cdqEffect p 1)
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x99]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdq_effect_step p) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdq_effect_exact p) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqEffect_footprint p 1).facts pre_rip)

private theorem spec_F7FD (p : BitVec 64) :
    EngineSpec p [0xF7, 0xFD] (DivPre (fun s => s.RIP = p) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect p 2 5)
      [.gpr 5, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xFD]) ?f
    (fun tsc pf => (StepEffectAt.of_model (idiv_r32_effect_step p 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (idiv_r32_effect_exact p 0xfd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((idivR32Effect_footprint p 2 5).facts (DivPre.of_stateOf pre_rip (by lift_reads)))

private theorem spec_4889FA (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xFA] (fun s => s.RIP = p) (movR64R64Effect p 2 7)
      [.gpr 7] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xFA]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xfa (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 2 7).facts pre_rip)

private theorem spec_4898 (p : BitVec 64) :
    EngineSpec p [0x48, 0x98] (fun s => s.RIP = p) (cdqeEffect p 2)
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step p 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact p 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqeEffect_footprint p 2).facts pre_rip)

private theorem spec_66662E0F1F840000000000 (p : BitVec 64) :
    EngineSpec p [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (fun _ => nopEffect p 11)
      [] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step p [0x66, 0x66, 0x2E] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact p [0x66, 0x66, 0x2E] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((nopEffect_footprint p 11).facts pre_rip)

private theorem spec_0F1F840000000000 (p : BitVec 64) :
    EngineSpec p [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (fun s => s.RIP = p) (fun _ => nopEffect p 8)
      [] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step p [] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact p [] (by kernel_decide) (by kernel_decide) (.sib 0 (some 0) 0 (.d32 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((nopEffect_footprint p 8).facts pre_rip)

private theorem spec_48890A (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x0A] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 2 .none) s (p + BitVec.ofNat 64 3)) 8)) (movM64R64Effect p 1 (.base 2 .none))
      [.gpr 1, .gpr 2] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x0A]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 1 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 1 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 1 (.base 2 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4883C210 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xC2, 0x10] (fun s => s.RIP = p) (addR64Imm8Effect p 2 0x10)
      [.gpr 2] [] [.reg 2, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC2, 0x10]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step p 0x48 0xc2 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact p 0x48 0xc2 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64Imm8Effect_footprint p 2 0x10).facts pre_rip)

private theorem spec_488942F8 (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0x42, 0xF8] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s (p + BitVec.ofNat 64 4)) 8)) (movM64R64Effect p 0 (.base 2 (.d8 0xf8)))
      [.gpr 0, .gpr 2] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x42, 0xF8]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 2 (.d8 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 2 (.d8 0xf8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM64R64Effect_footprint p 0 (.base 2 (.d8 0xf8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4C39D2 (p : BitVec 64) :
    EngineSpec p [0x4C, 0x39, 0xD2] (fun s => s.RIP = p) (cmpR64R64Effect p 2 10)
      [.gpr 2, .gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x39, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x4c 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x4c 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 2 10).facts pre_rip)

private theorem spec_4D01C6 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x01, 0xC6] (fun s => s.RIP = p) (addR64R64Effect p 14 8)
      [.gpr 14, .gpr 8] [] [.reg 14, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x01, 0xC6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4d 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4d 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 14 8).facts pre_rip)

private theorem spec_488B442418 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x44, 0x24, 0x18] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s (p + BitVec.ofNat 64 5)) 8)) (movR64M64Effect p 0 (.sib 4 none 0 (.d8 0x18)))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x44, 0x24, 0x18]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x18)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.sib 4 none 0 (.d8 0x18))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_8B0424 (p : BitVec 64) :
    EngineSpec p [0x8B, 0x04, 0x24] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect p 0 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x04, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data p 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data p 0 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32M32LowEffect_footprint p 0 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4489F8 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0xF8] (fun s => s.RIP = p) (movR32R32Effect p 3 0 15)
      [.gpr 15] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xF8]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step p 0x44 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact p 0x44 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR32R32Effect_footprint p 3 0 15).facts pre_rip)

private theorem spec_4D63FF (p : BitVec 64) :
    EngineSpec p [0x4D, 0x63, 0xFF] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 15 15)
      [.gpr 15] [] [.reg 15, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x4d (by kernel_decide) 0xff (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x4d (by kernel_decide) 0xff (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 15 15).facts pre_rip)

private theorem spec_4D01CE (p : BitVec 64) :
    EngineSpec p [0x4D, 0x01, 0xCE] (fun s => s.RIP = p) (addR64R64Effect p 14 9)
      [.gpr 14, .gpr 9] [] [.reg 14, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x01, 0xCE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4d 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4d 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 14 9).facts pre_rip)

private theorem spec_4D01D6 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x01, 0xD6] (fun s => s.RIP = p) (addR64R64Effect p 14 10)
      [.gpr 14, .gpr 10] [] [.reg 14, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x01, 0xD6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step p 0x4d 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact p 0x4d 0xd6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR64R64Effect_footprint p 14 10).facts pre_rip)

noncomputable def o_b8_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 80) (movR64R64Effect (π.pc code 80) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movR64R64Effect (π.pc code 80) 7 3) (Reg.operands [.gpr 3] [])) #v[59]
    (.nil))

theorem instr_b8_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 80)
      [0x48, 0x89, 0xDF] (o_b8_5 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 61), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 81) := by
  have f5 := (spec_4889DF (place_memory_map_weights.pc code 80)).facts
  have r5 := (spec_4889DF (place_memory_map_weights.pc code 80)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 61), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 81) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 81) (imulR32R32Effect (π.pc code 81) 3 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[61, 63]
    (.letOp (n := 68) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (imulR32R32Effect (π.pc code 81) 3 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[61, 63]
    (.nil))

theorem instr_b8_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 61), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 81)
      [0x0F, 0xAF, 0xF0] (o_b8_6 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 82) := by
  have f6 := (spec_0FAFF0 (place_memory_map_weights.pc code 81)).facts
  have r6 := (spec_0FAFF0 (place_memory_map_weights.pc code 81)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 82) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b8_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 82) (ForAllInputs (DataStorePre (π.pc code 82) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 82) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 82) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[67, 4]
    (.nil)

theorem instr_b8_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 82)
      [0x89, 0x74, 0x24, 0x08] (o_b8_7 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 83) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 82) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 82) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place_memory_map_weights.pc code 82) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_memory_map_weights.pc code 82) 6 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_memory_map_weights.pc code 82) 6 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x74, 0x24, 0x08]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_memory_map_weights.pc code 82) 6 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_memory_map_weights.pc code 82) 6 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 83) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b8 (π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.out (π.pc code 83) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 84)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 83) (ForAllInputs (DataPushPre (π.pc code 83))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 84)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 84⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 63), (1, 1), (2, 2), (3, 59), (4, 70), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 72) }))))

theorem last_b8 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 4), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 83)
      [0xE8, 0xD6, 0x47, 0x00, 0x00] (t_b8 place_memory_map_weights) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 83) (ForAllInputs (DataPushPre (place_memory_map_weights.pc code 83))) (callEffect (fun _ => (place_memory_map_weights.sym "malloc")) (place_memory_map_weights.pc code 84))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_memory_map_weights.pc code 83) (place_memory_map_weights.sym "malloc") (place_memory_map_weights.pc code 84)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xD6, 0x47, 0x00, 0x00]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_memory_map_weights.pc code 83) 0x47d6 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_memory_map_weights.pc code 83) 0x47d6 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 70) (InstrLastInside.out (n := 70) f8 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 71) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 59), (4, 70), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.sym "malloc") f8 r8 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 72) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b9_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 3 15 15) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 15] []) (.flag .SF)) #v[15, 15]
    (.letOp (n := 57) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 3 15 15) (EffectPart.reads (.flag .OF) [.gpr 15, .gpr 15] []) (.flag .OF)) #v[15, 15]
    (.letOp (n := 58) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (testR32R32Effect (π.pc code 84) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.nil))))

theorem instr_b9_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 9)) (place_memory_map_weights.pc code 84)
      [0x45, 0x85, 0xFF] (o_b9_0 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 85) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 84) (fun s => s.RIP = (place_memory_map_weights.pc code 84)) (testR32R32Effect (place_memory_map_weights.pc code 84) 3 15 15)
      [.gpr 15, .gpr 15] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place_memory_map_weights.pc code 84) 3 15 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step (place_memory_map_weights.pc code 84) 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact (place_memory_map_weights.pc code 84) 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 85) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 85) (movsxdR64M32Effect (π.pc code 85) 5 6 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 85) 5 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b9_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 85)
      [0x48, 0x63, 0x74, 0x24, 0x08] (o_b9_1 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 86) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 85) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place_memory_map_weights.pc code 85) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (place_memory_map_weights.pc code 85) 5 6 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((movsxdR64M32Effect_footprint (place_memory_map_weights.pc code 85) 5 6 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0x74, 0x24, 0x08]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data (place_memory_map_weights.pc code 85) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data (place_memory_map_weights.pc code 85) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 86) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b9_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 86) (movR64R64Effect (π.pc code 86) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR64R64Effect (π.pc code 86) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b9_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 86)
      [0x48, 0x89, 0xC7] (o_b9_2 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 87) := by
  have f2 := (spec_4889C7 (place_memory_map_weights.pc code 86)).facts
  have r2 := (spec_4889C7 (place_memory_map_weights.pc code 86)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 87) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b9 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 63) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))

theorem last_b9 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 87)
      [0x0F, 0x8E, 0x30, 0x03, 0x00, 0x00] (t_b9 place_memory_map_weights) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x30, 0x03, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_memory_map_weights.pc code 87) 14 0x330))
    (fun _ => (jcc_rel32_effect_exact (place_memory_map_weights.pc code 87) 14 0x330))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_memory_map_weights.blockAddr code 35) (fall := place_memory_map_weights.blockAddr code 10) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b10_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 88) (movR32R32Effect (π.pc code 88) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR32R32Effect (π.pc code 88) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b10_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 10)) (place_memory_map_weights.pc code 88)
      [0x89, 0xF0] (o_b10_0 place_memory_map_weights)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 89) := by
  have f0 := (spec_89F0 (place_memory_map_weights.pc code 88)).facts
  have r0 := (spec_89F0 (place_memory_map_weights.pc code 88)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 89) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 89) (leaR64Effect (π.pc code 89) 10 (.sib 3 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3, .gpr 7] []) (.reg (.gpr 10))) #v[3, 7]
    (.letOp (n := 58) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR64Effect (π.pc code 89) 10 (.sib 3 (some 7) 0 .none)) (Reg.operands [.gpr 3, .gpr 7] [])) #v[3, 7]
    (.nil))

theorem instr_b10_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 89)
      [0x4C, 0x8D, 0x14, 0x3B] (o_b10_1 place_memory_map_weights)
      rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 90) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 89) (fun s => s.RIP = (place_memory_map_weights.pc code 89)) (leaR64Effect (place_memory_map_weights.pc code 89) 10 (.sib 3 (some 7) 0 .none))
      [.gpr 3, .gpr 7] [] [.reg 10, .rip] :=
    ((leaR64Effect_footprint (place_memory_map_weights.pc code 89) 10 (.sib 3 (some 7) 0 .none)).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x14, 0x3B]) f1
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_memory_map_weights.pc code 89) 0x4c (by kernel_decide) 2 (.sib 3 (some 7) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_memory_map_weights.pc code 89) 0x4c (by kernel_decide) 2 (.sib 3 (some 7) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 90) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b10_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 90)
      [0x4C, 0x89, 0xF1] (o_b10_2 place_memory_map_weights)
      rmap%[(0, 55), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 91) := by
  have f2 := (spec_4C89F1 (place_memory_map_weights.pc code 90)).facts
  have r2 := (spec_4C89F1 (place_memory_map_weights.pc code 90)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 91) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 91) (cdqEffect (π.pc code 91) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (cdqEffect (π.pc code 91) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b10_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 91)
      [0x99] (o_b10_3 place_memory_map_weights)
      rmap%[(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 92) := by
  have f3 := (spec_99 (place_memory_map_weights.pc code 91)).facts
  have r3 := (spec_99 (place_memory_map_weights.pc code 91)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 92) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 92) (idivR32Effect (π.pc code 92) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 61, 55]
    (.letOp (n := 64) (.exec (π.pc code 92) (DivPre (fun s => s.RIP = (π.pc code 92)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 92) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 61, 55]
    (.nil))

theorem instr_b10_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 92)
      [0xF7, 0xFD] (o_b10_4 place_memory_map_weights)
      rmap%[(0, 63), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 93) := by
  have f4 := (spec_F7FD (place_memory_map_weights.pc code 92)).facts
  have r4 := (spec_F7FD (place_memory_map_weights.pc code 92)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 93) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 93) (movR64R64Effect (π.pc code 93) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR64R64Effect (π.pc code 93) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b10_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 93)
      [0x48, 0x89, 0xFA] (o_b10_5 place_memory_map_weights)
      rmap%[(0, 63), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 94) := by
  have f5 := (spec_4889FA (place_memory_map_weights.pc code 93)).facts
  have r5 := (spec_4889FA (place_memory_map_weights.pc code 93)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 94) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 94) (cdqeEffect (π.pc code 94) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (cdqeEffect (π.pc code 94) 2) (Reg.operands [.gpr 0] [])) #v[63]
    (.nil))

theorem instr_b10_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 94)
      [0x48, 0x98] (o_b10_6 place_memory_map_weights)
      rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 95) := by
  have f6 := (spec_4898 (place_memory_map_weights.pc code 94)).facts
  have r6 := (spec_4898 (place_memory_map_weights.pc code 94)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 95) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 95) (leaR64Effect (π.pc code 95) 8 (.sib 6 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6, .gpr 0] []) (.reg (.gpr 8))) #v[6, 67]
    (.letOp (n := 70) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (leaR64Effect (π.pc code 95) 8 (.sib 6 (some 0) 2 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 67]
    (.nil))

theorem instr_b10_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 95)
      [0x4C, 0x8D, 0x04, 0x86] (o_b10_7 place_memory_map_weights)
      rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 96) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 95) (fun s => s.RIP = (place_memory_map_weights.pc code 95)) (leaR64Effect (place_memory_map_weights.pc code 95) 8 (.sib 6 (some 0) 2 .none))
      [.gpr 6, .gpr 0] [] [.reg 8, .rip] :=
    ((leaR64Effect_footprint (place_memory_map_weights.pc code 95) 8 (.sib 6 (some 0) 2 .none)).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x04, 0x86]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_memory_map_weights.pc code 95) 0x4c (by kernel_decide) 0 (.sib 6 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_memory_map_weights.pc code 95) 0x4c (by kernel_decide) 0 (.sib 6 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 96) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b10_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (fun _ => nopEffect (π.pc code 96) 11) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b10_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 96)
      [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b10_8 place_memory_map_weights)
      rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 97) := by
  have f8 := (spec_66662E0F1F840000000000 (place_memory_map_weights.pc code 96)).facts
  have r8 := (spec_66662E0F1F840000000000 (place_memory_map_weights.pc code 96)).run cm blockCode
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 97) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b10 (π : Placement) : Body LinuxUser.KernelData 72 :=
  .letOp (n := 72) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (fun _ => nopEffect (π.pc code 97) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩))

theorem last_b10 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 97)
      [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (t_b10 place_memory_map_weights) := by
  have f9 := (spec_0F1F840000000000 (place_memory_map_weights.pc code 97)).facts
  have r9 := (spec_0F1F840000000000 (place_memory_map_weights.pc code 97)).run cm blockCode
  exact InstrLast.ofInside (n := 72) (InstrLastInside.exec (n := 72) (ρ' := rmap%[(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_memory_map_weights.pc code 98)) f9 r9 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 73) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b11_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 98) (leaR64Effect (π.pc code 98) 0 (.sib 6 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 1] []) (.reg (.gpr 0))) #v[6, 1]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (leaR64Effect (π.pc code 98) 0 (.sib 6 (some 1) 0 .none)) (Reg.operands [.gpr 6, .gpr 1] [])) #v[6, 1]
    (.nil))

theorem instr_b11_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 11)) (place_memory_map_weights.pc code 98)
      [0x48, 0x8D, 0x04, 0x0E] (o_b11_0 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 99) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 98) (fun s => s.RIP = (place_memory_map_weights.pc code 98)) (leaR64Effect (place_memory_map_weights.pc code 98) 0 (.sib 6 (some 1) 0 .none))
      [.gpr 6, .gpr 1] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_memory_map_weights.pc code 98) 0 (.sib 6 (some 1) 0 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x04, 0x0E]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_memory_map_weights.pc code 98) 0x48 (by kernel_decide) 0 (.sib 6 (some 1) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_memory_map_weights.pc code 98) 0x48 (by kernel_decide) 0 (.sib 6 (some 1) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 99) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 99) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 99) 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.nil)

theorem instr_b11_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 99)
      [0x48, 0x89, 0x0A] (o_b11_1 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 100) := by
  have f1 := (spec_48890A (place_memory_map_weights.pc code 99)).facts
  have r1 := (spec_48890A (place_memory_map_weights.pc code 99)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 100) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b11_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 100) (addR64Imm8Effect (π.pc code 100) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (addR64Imm8Effect (π.pc code 100) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b11_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 100)
      [0x48, 0x83, 0xC2, 0x10] (o_b11_2 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 101) := by
  have f2 := (spec_4883C210 (place_memory_map_weights.pc code 100)).facts
  have r2 := (spec_4883C210 (place_memory_map_weights.pc code 100)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 101) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 101) (addR64R64Effect (π.pc code 101) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8] []) (.reg (.gpr 1))) #v[1, 8]
    (.letOp (n := 61) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (addR64R64Effect (π.pc code 101) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.nil))

theorem instr_b11_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 101)
      [0x4C, 0x01, 0xC1] (o_b11_3 place_memory_map_weights)
      rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 102) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 101) (fun s => s.RIP = (place_memory_map_weights.pc code 101)) (addR64R64Effect (place_memory_map_weights.pc code 101) 1 8)
      [.gpr 1, .gpr 8] [] [.reg 1, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_memory_map_weights.pc code 101) 1 8).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xC1]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_memory_map_weights.pc code 101) 0x4c 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_memory_map_weights.pc code 101) 0x4c 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 102) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b11_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 102) (ForAllInputs (DataStorePre (π.pc code 102) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 102) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 102) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.nil)

theorem instr_b11_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 102)
      [0x48, 0x89, 0x42, 0xF8] (o_b11_4 place_memory_map_weights)
      rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 103) := by
  have f4 := (spec_488942F8 (place_memory_map_weights.pc code 102)).facts
  have r4 := (spec_488942F8 (place_memory_map_weights.pc code 102)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 103) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b11_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 103) (cmpR64R64Effect (π.pc code 103) 2 10) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 10] []) (.flag .ZF)) #v[58, 10]
    (.letOp (n := 64) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (cmpR64R64Effect (π.pc code 103) 2 10) (Reg.operands [.gpr 2, .gpr 10] [])) #v[58, 10]
    (.nil))

theorem instr_b11_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 103)
      [0x4C, 0x39, 0xD2] (o_b11_5 place_memory_map_weights)
      rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 104) := by
  have f5 := (spec_4C39D2 (place_memory_map_weights.pc code 103)).facts
  have r5 := (spec_4C39D2 (place_memory_map_weights.pc code 103)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 104) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b11 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 11, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 12, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b11 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 104)
      [0x75, 0xE9] (t_b11 place_memory_map_weights) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xE9])
    (fun _ => (jcc_rel8_effect_step (place_memory_map_weights.pc code 104) 5 0xe9))
    (fun _ => (jcc_rel8_effect_exact (place_memory_map_weights.pc code 104) 5 0xe9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_memory_map_weights.blockAddr code 11) (fall := place_memory_map_weights.blockAddr code 12) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b12_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 105) (leaR32Effect (π.pc code 105) 4 0 (.base 15 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (leaR32Effect (π.pc code 105) 4 0 (.base 15 (.d8 0xff))) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b12_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 12)) (place_memory_map_weights.pc code 105)
      [0x41, 0x8D, 0x47, 0xFF] (o_b12_0 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 106) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 105) (fun s => s.RIP = (place_memory_map_weights.pc code 105)) (leaR32Effect (place_memory_map_weights.pc code 105) 4 0 (.base 15 (.d8 0xff)))
      [.gpr 15] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place_memory_map_weights.pc code 105) 4 0 (.base 15 (.d8 0xff))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x47, 0xFF]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_memory_map_weights.pc code 105) 0x41 (by kernel_decide) 0 (.base 15 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_memory_map_weights.pc code 105) 0x41 (by kernel_decide) 0 (.base 15 (.d8 0xff)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 106) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 106) (addR64R64Effect (π.pc code 106) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 8] []) (.reg (.gpr 14))) #v[14, 8]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (addR64R64Effect (π.pc code 106) 14 8) (Reg.operands [.gpr 14, .gpr 8] [])) #v[14, 8]
    (.nil))

theorem instr_b12_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 106)
      [0x4D, 0x01, 0xC6] (o_b12_1 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 107) := by
  have f1 := (spec_4D01C6 (place_memory_map_weights.pc code 106)).facts
  have r1 := (spec_4D01C6 (place_memory_map_weights.pc code 106)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 107) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 107) (movR32M32Effect (π.pc code 107) 15 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 107) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 107) 15 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b12_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 107)
      [0x44, 0x8B, 0x7C, 0x24, 0x10] (o_b12_2 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 108) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 107) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_memory_map_weights.pc code 107) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (place_memory_map_weights.pc code 107) 15 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 15, .rip] :=
    ((movR32M32Effect_footprint (place_memory_map_weights.pc code 107) 15 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x7C, 0x24, 0x10]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place_memory_map_weights.pc code 107) 0x44 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place_memory_map_weights.pc code 107) 0x44 (by kernel_decide) 7 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 108) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 62 :=
  .letOp (n := 61) (.exec (π.pc code 108) (ForAllInputs (DataStorePre (π.pc code 108) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x20)) s ((π.pc code 108) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 108) 7 (.sib 12 none 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.nil)

theorem instr_b12_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 108)
      [0x49, 0x89, 0x7C, 0x24, 0x20] (o_b12_3 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 109) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 108) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 108) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x20)) s ((place_memory_map_weights.pc code 108) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 108) 7 (.sib 12 none 0 (.d8 0x20)))
      [.gpr 7, .gpr 12] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 108) 7 (.sib 12 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0x7C, 0x24, 0x20]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 108) 0x49 (by kernel_decide) 7 (.sib 12 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 108) 0x49 (by kernel_decide) 7 (.sib 12 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 61) (InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 109) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 109) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 109) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b12_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 109)
      [0x48, 0x89, 0x44, 0x24, 0x08] (o_b12_4 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 110) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 109) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place_memory_map_weights.pc code 109) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 109) 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 109) 0 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x08]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 109) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 109) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 110) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 110) (imulR64R64Effect (π.pc code 110) 4 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[55, 8]
    (.letOp (n := 64) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (imulR64R64Effect (π.pc code 110) 4 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[55, 8]
    (.nil))

theorem instr_b12_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 110)
      [0x49, 0x0F, 0xAF, 0xC0] (o_b12_5 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 111) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 110) (fun s => s.RIP = (place_memory_map_weights.pc code 110)) (imulR64R64Effect (place_memory_map_weights.pc code 110) 4 0 8)
      [.gpr 0, .gpr 8] [] [.reg 0, .flags, .rip] :=
    ((imulR64R64Effect_footprint (place_memory_map_weights.pc code 110) 4 0 8).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x0F, 0xAF, 0xC0]) f5
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_effect_step (place_memory_map_weights.pc code 110) 0x49 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_effect_exact (place_memory_map_weights.pc code 110) 0x49 (by kernel_decide) 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 111) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 111) (movR64R64Effect (π.pc code 111) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movR64R64Effect (π.pc code 111) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b12_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 111)
      [0x48, 0x89, 0xDF] (o_b12_6 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 112) := by
  have f6 := (spec_4889DF (place_memory_map_weights.pc code 111)).facts
  have r6 := (spec_4889DF (place_memory_map_weights.pc code 111)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 112) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 68 :=
  .letOp (n := 67) (.exec (π.pc code 112) (ForAllInputs (DataStorePre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 112) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 112) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.nil)

theorem instr_b12_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 112)
      [0x48, 0x89, 0x74, 0x24, 0x40] (o_b12_7 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 113) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 112) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_memory_map_weights.pc code 112) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 112) 6 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 112) 6 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x74, 0x24, 0x40]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 112) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 112) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 67) (InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 113) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 69 :=
  .letOp (n := 68) (.exec (π.pc code 113) (ForAllInputs (DataStorePre (π.pc code 113) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 113) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 113) 8 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.nil)

theorem instr_b12_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 113)
      [0x4C, 0x89, 0x44, 0x24, 0x38] (o_b12_8 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 114) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 113) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 113) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((place_memory_map_weights.pc code 113) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 113) 8 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 113) 8 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x44, 0x24, 0x38]) f8
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 113) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 113) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 68) (InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 114) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 114) (ForAllInputs (DataStorePre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 114) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 114) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[63, 4]
    (.nil)

theorem instr_b12_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 114)
      [0x48, 0x89, 0x44, 0x24, 0x30] (o_b12_9 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 115) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 114) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((place_memory_map_weights.pc code 114) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 114) 0 (.sib 4 none 0 (.d8 0x30)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 114) 0 (.sib 4 none 0 (.d8 0x30))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0x30]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 114) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 114) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 115) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b12_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 70 72 :=
  .letOp (n := 70) (.out (π.pc code 115) (addR64R64Effect (π.pc code 115) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 0] []) (.reg (.gpr 14))) #v[57, 63]
    (.letOp (n := 71) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR64R64Effect (π.pc code 115) 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[57, 63]
    (.nil))

theorem instr_b12_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 70) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 115)
      [0x49, 0x01, 0xC6] (o_b12_10 place_memory_map_weights)
      rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 116) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 115) (fun s => s.RIP = (place_memory_map_weights.pc code 115)) (addR64R64Effect (place_memory_map_weights.pc code 115) 14 0)
      [.gpr 14, .gpr 0] [] [.reg 14, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_memory_map_weights.pc code 115) 14 0).facts pre_rip)
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x01, 0xC6]) f10
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_memory_map_weights.pc code 115) 0x49 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_memory_map_weights.pc code 115) 0x49 0xc6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 70) (InstrInsideOn.out (n := 70) f10 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 116) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 72 74 :=
  .letOp (n := 72) (.out (π.pc code 116) (movR64M64Effect (π.pc code 116) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 116) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 116) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b12_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 72) engineMachine cm blockCode rmap%[(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 116)
      [0x48, 0x8B, 0x44, 0x24, 0x18] (o_b12_11 place_memory_map_weights)
      rmap%[(0, 72), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 117) := by
  have f11 := (spec_488B442418 (place_memory_map_weights.pc code 116)).facts
  have r11 := (spec_488B442418 (place_memory_map_weights.pc code 116)).run cm blockCode
  refine InstrStepOn.ofInside (n := 72) (InstrInsideOn.out (n := 72) f11 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 73) (ρ' := rmap%[(0, 72), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 117) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 74 76 :=
  .letOp (n := 74) (.out (π.pc code 117) (imulR32M32Effect (π.pc code 117) 5 15 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[59, 72]
    (.letOp (n := 75) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 117) + BitVec.ofNat 64 5)) 4)) (imulR32M32Effect (π.pc code 117) 5 15 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 15, .gpr 0] [])) #v[59, 72]
    (.nil))

theorem instr_b12_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 74) engineMachine cm blockCode rmap%[(0, 72), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 117)
      [0x44, 0x0F, 0xAF, 0x78, 0x10] (o_b12_12 place_memory_map_weights)
      rmap%[(0, 72), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 118) := by
  have f12 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 117) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 117) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((place_memory_map_weights.pc code 117) + BitVec.ofNat 64 5)) 4)) (imulR32M32Effect (place_memory_map_weights.pc code 117) 5 15 (.base 0 (.d8 0x10)))
      [.gpr 15, .gpr 0] [] [.reg 15, .flags, .rip] :=
    ((imulR32M32Effect_footprint (place_memory_map_weights.pc code 117) 5 15 (.base 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r12 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x0F, 0xAF, 0x78, 0x10]) f12
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (imul_r32_m32_rex_effect_step_data (place_memory_map_weights.pc code 117) 0x44 (by kernel_decide) 7 (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (imul_r32_m32_rex_effect_exact_data (place_memory_map_weights.pc code 117) 0x44 (by kernel_decide) 7 (.base 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 74) (InstrInsideOn.out (n := 74) f12 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 72), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 118) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 76 78 :=
  .letOp (n := 76) (.out (π.pc code 118) (movR32M32LowEffect (π.pc code 118) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 77) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 118) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 118) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b12_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 76) engineMachine cm blockCode rmap%[(0, 72), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 118)
      [0x8B, 0x04, 0x24] (o_b12_13 place_memory_map_weights)
      rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 119) := by
  have f13 := (spec_8B0424 (place_memory_map_weights.pc code 118)).facts
  have r13 := (spec_8B0424 (place_memory_map_weights.pc code 118)).run cm blockCode
  refine InstrStepOn.ofInside (n := 76) (InstrInsideOn.out (n := 76) f13 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 77) (ρ' := rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 119) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b12_14 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 78 80 :=
  .letOp (n := 78) (.out (π.pc code 119) (imulR32R32Effect (π.pc code 119) 4 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[74, 76]
    (.letOp (n := 79) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (imulR32R32Effect (π.pc code 119) 4 15 0) (Reg.operands [.gpr 15, .gpr 0] [])) #v[74, 76]
    (.nil))

theorem instr_b12_14 (cm blockCode : CodeMap) :
    InstrStepOn (n := 78) engineMachine cm blockCode rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 119)
      [0x44, 0x0F, 0xAF, 0xF8] (o_b12_14 place_memory_map_weights)
      rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 120) := by
  have f14 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 119) (fun s => s.RIP = (place_memory_map_weights.pc code 119)) (imulR32R32Effect (place_memory_map_weights.pc code 119) 4 15 0)
      [.gpr 15, .gpr 0] [] [.reg 15, .flags, .rip] :=
    ((imulR32R32Effect_footprint (place_memory_map_weights.pc code 119) 4 15 0).facts pre_rip)
  have r14 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x0F, 0xAF, 0xF8]) f14
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_rex_effect_step (place_memory_map_weights.pc code 119) 0x44 (by kernel_decide) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_rex_effect_exact (place_memory_map_weights.pc code 119) 0x44 (by kernel_decide) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 78) (InstrInsideOn.out (n := 78) f14 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 120) f14 r14 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b12 (π : Placement) : Body LinuxUser.KernelData 80 :=
  .letOp (n := 80) (.out (π.pc code 120) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 121)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 81) (.exec (π.pc code 120) (ForAllInputs (DataPushPre (π.pc code 120))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 121)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 82) (.const ⟨64, π.pc code 121⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 76), (1, 1), (2, 2), (3, 3), (4, 80), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 82) }))))

theorem last_b12 (cm blockCode : CodeMap) :
    InstrLast (n := 80) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 120)
      [0xE8, 0x41, 0x47, 0x00, 0x00] (t_b12 place_memory_map_weights) := by
  have f15 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 120) (ForAllInputs (DataPushPre (place_memory_map_weights.pc code 120))) (callEffect (fun _ => (place_memory_map_weights.sym "malloc")) (place_memory_map_weights.pc code 121))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_memory_map_weights.pc code 120) (place_memory_map_weights.sym "malloc") (place_memory_map_weights.pc code 121)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r15 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0x41, 0x47, 0x00, 0x00]) f15
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_memory_map_weights.pc code 120) 0x4741 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_memory_map_weights.pc code 120) 0x4741 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 80) (InstrLastInside.out (n := 80) f15 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 81) (ρ' := rmap%[(0, 76), (1, 1), (2, 2), (3, 3), (4, 80), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.sym "malloc") f15 r15 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 82) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b13_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 121) (movR64M64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 121) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b13_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 13)) (place_memory_map_weights.pc code 121)
      [0x48, 0x8B, 0x74, 0x24, 0x40] (o_b13_0 place_memory_map_weights)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 122) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 121) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_memory_map_weights.pc code 121) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 121) 6 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x74, 0x24, 0x40]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 121) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 121) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 122) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 122) (movR64M64Effect (π.pc code 122) 8 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 122) (ForAllInputs (DataLoadPre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 122) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 122) 8 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b13_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 122)
      [0x4C, 0x8B, 0x44, 0x24, 0x38] (o_b13_1 place_memory_map_weights)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 123) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 122) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((place_memory_map_weights.pc code 122) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 122) 8 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 8, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 122) 8 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x44, 0x24, 0x38]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 122) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 122) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 123) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 123) (movR64R64Effect (π.pc code 123) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (movR64R64Effect (π.pc code 123) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b13_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 123)
      [0x4C, 0x89, 0xF7] (o_b13_2 place_memory_map_weights)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 124) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 123) (fun s => s.RIP = (place_memory_map_weights.pc code 123)) (movR64R64Effect (place_memory_map_weights.pc code 123) 7 14)
      [.gpr 14] [] [.reg 7, .rip] :=
    ((movR64R64Effect_footprint (place_memory_map_weights.pc code 123) 7 14).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0xF7]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_memory_map_weights.pc code 123) 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_memory_map_weights.pc code 123) 0x4c 0xf7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 124) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 124) (movR64R64Effect (π.pc code 124) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movR64R64Effect (π.pc code 124) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b13_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 124)
      [0x48, 0x89, 0xC1] (o_b13_3 place_memory_map_weights)
      rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 125) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 124) (fun s => s.RIP = (place_memory_map_weights.pc code 124)) (movR64R64Effect (place_memory_map_weights.pc code 124) 1 0)
      [.gpr 0] [] [.reg 1, .rip] :=
    ((movR64R64Effect_footprint (place_memory_map_weights.pc code 124) 1 0).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xC1]) f3
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_memory_map_weights.pc code 124) 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_memory_map_weights.pc code 124) 0x48 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 125) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 125) (movR32R32Effect (π.pc code 125) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 64) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (movR32R32Effect (π.pc code 125) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b13_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 125)
      [0x44, 0x89, 0xF8] (o_b13_4 place_memory_map_weights)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 126) := by
  have f4 := (spec_4489F8 (place_memory_map_weights.pc code 125)).facts
  have r4 := (spec_4489F8 (place_memory_map_weights.pc code 125)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 126) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 126) (movsxdR64R32Effect (π.pc code 126) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 66) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movsxdR64R32Effect (π.pc code 126) 3 15 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b13_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 126)
      [0x4D, 0x63, 0xFF] (o_b13_5 place_memory_map_weights)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 127) := by
  have f5 := (spec_4D63FF (place_memory_map_weights.pc code 126)).facts
  have r5 := (spec_4D63FF (place_memory_map_weights.pc code 126)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 127) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 127) (leaR64Effect (π.pc code 127) 10 (.sib 3 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3, .gpr 1] []) (.reg (.gpr 10))) #v[3, 61]
    (.letOp (n := 68) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (leaR64Effect (π.pc code 127) 10 (.sib 3 (some 1) 0 .none)) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 61]
    (.nil))

theorem instr_b13_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 127)
      [0x4C, 0x8D, 0x14, 0x0B] (o_b13_6 place_memory_map_weights)
      rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 128) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 127) (fun s => s.RIP = (place_memory_map_weights.pc code 127)) (leaR64Effect (place_memory_map_weights.pc code 127) 10 (.sib 3 (some 1) 0 .none))
      [.gpr 3, .gpr 1] [] [.reg 10, .rip] :=
    ((leaR64Effect_footprint (place_memory_map_weights.pc code 127) 10 (.sib 3 (some 1) 0 .none)).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8D, 0x14, 0x0B]) f6
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_memory_map_weights.pc code 127) 0x4c (by kernel_decide) 2 (.sib 3 (some 1) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_memory_map_weights.pc code 127) 0x4c (by kernel_decide) 2 (.sib 3 (some 1) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 128) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 128) (cdqEffect (π.pc code 128) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (cdqEffect (π.pc code 128) 1) (Reg.operands [.gpr 0] [])) #v[63]
    (.nil))

theorem instr_b13_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 128)
      [0x99] (o_b13_7 place_memory_map_weights)
      rmap%[(0, 63), (1, 61), (2, 69), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 129) := by
  have f7 := (spec_99 (place_memory_map_weights.pc code 128)).facts
  have r7 := (spec_99 (place_memory_map_weights.pc code 128)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 63), (1, 61), (2, 69), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 129) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 129) (idivR32Effect (π.pc code 129) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 69, 63]
    (.letOp (n := 72) (.exec (π.pc code 129) (DivPre (fun s => s.RIP = (π.pc code 129)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 129) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 69, 63]
    (.nil))

theorem instr_b13_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 63), (1, 61), (2, 69), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 129)
      [0xF7, 0xFD] (o_b13_8 place_memory_map_weights)
      rmap%[(0, 71), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 130) := by
  have f8 := (spec_F7FD (place_memory_map_weights.pc code 129)).facts
  have r8 := (spec_F7FD (place_memory_map_weights.pc code 129)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 71), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 130) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 75 :=
  .letOp (n := 73) (.out (π.pc code 130) (movR64R64Effect (π.pc code 130) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 74) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movR64R64Effect (π.pc code 130) 2 1) (Reg.operands [.gpr 1] [])) #v[61]
    (.nil))

theorem instr_b13_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 71), (1, 61), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 130)
      [0x48, 0x89, 0xCA] (o_b13_9 place_memory_map_weights)
      rmap%[(0, 71), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 131) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 130) (fun s => s.RIP = (place_memory_map_weights.pc code 130)) (movR64R64Effect (place_memory_map_weights.pc code 130) 2 1)
      [.gpr 1] [] [.reg 2, .rip] :=
    ((movR64R64Effect_footprint (place_memory_map_weights.pc code 130) 2 1).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xCA]) f9
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_memory_map_weights.pc code 130) 0x48 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_memory_map_weights.pc code 130) 0x48 0xca (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 74) (ρ' := rmap%[(0, 71), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 131) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_10 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 75 77 :=
  .letOp (n := 75) (.out (π.pc code 131) (cdqeEffect (π.pc code 131) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (cdqeEffect (π.pc code 131) 2) (Reg.operands [.gpr 0] [])) #v[71]
    (.nil))

theorem instr_b13_10 (cm blockCode : CodeMap) :
    InstrStepOn (n := 75) engineMachine cm blockCode rmap%[(0, 71), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 131)
      [0x48, 0x98] (o_b13_10 place_memory_map_weights)
      rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 132) := by
  have f10 := (spec_4898 (place_memory_map_weights.pc code 131)).facts
  have r10 := (spec_4898 (place_memory_map_weights.pc code 131)).run cm blockCode
  refine InstrStepOn.ofInside (n := 75) (InstrInsideOn.out (n := 75) f10 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 132) f10 r10 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_11 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 77 79 :=
  .letOp (n := 77) (.out (π.pc code 132) (leaR64Effect (π.pc code 132) 9 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15, .gpr 0] []) (.reg (.gpr 9))) #v[65, 75]
    (.letOp (n := 78) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (leaR64Effect (π.pc code 132) 9 (.sib 15 (some 0) 2 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[65, 75]
    (.nil))

theorem instr_b13_11 (cm blockCode : CodeMap) :
    InstrStepOn (n := 77) engineMachine cm blockCode rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 132)
      [0x4D, 0x8D, 0x0C, 0x87] (o_b13_11 place_memory_map_weights)
      rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 133) := by
  have f11 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 132) (fun s => s.RIP = (place_memory_map_weights.pc code 132)) (leaR64Effect (place_memory_map_weights.pc code 132) 9 (.sib 15 (some 0) 2 .none))
      [.gpr 15, .gpr 0] [] [.reg 9, .rip] :=
    ((leaR64Effect_footprint (place_memory_map_weights.pc code 132) 9 (.sib 15 (some 0) 2 .none)).facts pre_rip)
  have r11 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x8D, 0x0C, 0x87]) f11
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_memory_map_weights.pc code 132) 0x4d (by kernel_decide) 1 (.sib 15 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_memory_map_weights.pc code 132) 0x4d (by kernel_decide) 1 (.sib 15 (some 0) 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 77) (InstrInsideOn.out (n := 77) f11 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 78) (ρ' := rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 133) f11 r11 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b13_12 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 79 80 :=
  .letOp (n := 79) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (fun _ => nopEffect (π.pc code 133) 11) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b13_12 (cm blockCode : CodeMap) :
    InstrStepOn (n := 79) engineMachine cm blockCode rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 133)
      [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b13_12 place_memory_map_weights)
      rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 134) := by
  have f12 := (spec_66662E0F1F840000000000 (place_memory_map_weights.pc code 133)).facts
  have r12 := (spec_66662E0F1F840000000000 (place_memory_map_weights.pc code 133)).run cm blockCode
  exact InstrStepOn.ofInside (n := 79) (InstrInsideOn.exec (n := 79) (ρ' := rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 134) f12 r12 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b13_13 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 80 81 :=
  .letOp (n := 80) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (fun _ => nopEffect (π.pc code 134) 11) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b13_13 (cm blockCode : CodeMap) :
    InstrStepOn (n := 80) engineMachine cm blockCode rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 134)
      [0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (o_b13_13 place_memory_map_weights)
      rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 135) := by
  have f13 := (spec_66662E0F1F840000000000 (place_memory_map_weights.pc code 134)).facts
  have r13 := (spec_66662E0F1F840000000000 (place_memory_map_weights.pc code 134)).run cm blockCode
  exact InstrStepOn.ofInside (n := 80) (InstrInsideOn.exec (n := 80) (ρ' := rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 135) f13 r13 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b13 (π : Placement) : Body LinuxUser.KernelData 81 :=
  .letOp (n := 81) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (fun _ => nopEffect (π.pc code 135) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))

theorem last_b13 (cm blockCode : CodeMap) :
    InstrLast (n := 81) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 135)
      [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00] (t_b13 place_memory_map_weights) := by
  have f14 := (spec_0F1F840000000000 (place_memory_map_weights.pc code 135)).facts
  have r14 := (spec_0F1F840000000000 (place_memory_map_weights.pc code 135)).run cm blockCode
  exact InstrLast.ofInside (n := 81) (InstrLastInside.exec (n := 81) (ρ' := rmap%[(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_memory_map_weights.pc code 136)) f14 r14 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 82) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b14_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 136) (leaR64Effect (π.pc code 136) 0 (.sib 15 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 7] []) (.reg (.gpr 0))) #v[15, 7]
    (.letOp (n := 56) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (leaR64Effect (π.pc code 136) 0 (.sib 15 (some 7) 0 .none)) (Reg.operands [.gpr 15, .gpr 7] [])) #v[15, 7]
    (.nil))

theorem instr_b14_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 14)) (place_memory_map_weights.pc code 136)
      [0x49, 0x8D, 0x04, 0x3F] (o_b14_0 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 137) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 136) (fun s => s.RIP = (place_memory_map_weights.pc code 136)) (leaR64Effect (place_memory_map_weights.pc code 136) 0 (.sib 15 (some 7) 0 .none))
      [.gpr 15, .gpr 7] [] [.reg 0, .rip] :=
    ((leaR64Effect_footprint (place_memory_map_weights.pc code 136) 0 (.sib 15 (some 7) 0 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x8D, 0x04, 0x3F]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place_memory_map_weights.pc code 136) 0x49 (by kernel_decide) 0 (.sib 15 (some 7) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place_memory_map_weights.pc code 136) 0x49 (by kernel_decide) 0 (.sib 15 (some 7) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 137) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 137) (ForAllInputs (DataStorePre (π.pc code 137) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 137) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 137) 7 (.base 2 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.nil)

theorem instr_b14_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 137)
      [0x48, 0x89, 0x3A] (o_b14_1 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 138) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 137) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 137) (fun s => AddrMode.addr (.base 2 .none) s ((place_memory_map_weights.pc code 137) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 137) 7 (.base 2 .none))
      [.gpr 7, .gpr 2] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 137) 7 (.base 2 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x3A]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 137) 0x48 (by kernel_decide) 7 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 137) 0x48 (by kernel_decide) 7 (.base 2 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 138) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b14_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 138) (addR64Imm8Effect (π.pc code 138) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (addR64Imm8Effect (π.pc code 138) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b14_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 138)
      [0x48, 0x83, 0xC2, 0x10] (o_b14_2 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 139) := by
  have f2 := (spec_4883C210 (place_memory_map_weights.pc code 138)).facts
  have r2 := (spec_4883C210 (place_memory_map_weights.pc code 138)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 139) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 139) (addR64R64Effect (π.pc code 139) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 9] []) (.reg (.gpr 7))) #v[7, 9]
    (.letOp (n := 61) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (addR64R64Effect (π.pc code 139) 7 9) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.nil))

theorem instr_b14_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 139)
      [0x4C, 0x01, 0xCF] (o_b14_3 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 140) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 139) (fun s => s.RIP = (place_memory_map_weights.pc code 139)) (addR64R64Effect (place_memory_map_weights.pc code 139) 7 9)
      [.gpr 7, .gpr 9] [] [.reg 7, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_memory_map_weights.pc code 139) 7 9).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xCF]) f3
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_memory_map_weights.pc code 139) 0x4c 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_memory_map_weights.pc code 139) 0x4c 0xcf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 140) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b14_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 140) (ForAllInputs (DataStorePre (π.pc code 140) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 140) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 140) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.nil)

theorem instr_b14_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 140)
      [0x48, 0x89, 0x42, 0xF8] (o_b14_4 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 141) := by
  have f4 := (spec_488942F8 (place_memory_map_weights.pc code 140)).facts
  have r4 := (spec_488942F8 (place_memory_map_weights.pc code 140)).run cm blockCode
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 141) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b14_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 141) (cmpR64R64Effect (π.pc code 141) 2 10) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 10] []) (.flag .ZF)) #v[58, 10]
    (.letOp (n := 64) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (cmpR64R64Effect (π.pc code 141) 2 10) (Reg.operands [.gpr 2, .gpr 10] [])) #v[58, 10]
    (.nil))

theorem instr_b14_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 141)
      [0x4C, 0x39, 0xD2] (o_b14_5 place_memory_map_weights)
      rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 142) := by
  have f5 := (spec_4C39D2 (place_memory_map_weights.pc code 141)).facts
  have r5 := (spec_4C39D2 (place_memory_map_weights.pc code 141)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 142) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b14 (_π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))

theorem last_b14 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 142)
      [0x75, 0xE9] (t_b14 place_memory_map_weights) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0xE9])
    (fun _ => (jcc_rel8_effect_step (place_memory_map_weights.pc code 142) 5 0xe9))
    (fun _ => (jcc_rel8_effect_exact (place_memory_map_weights.pc code 142) 5 0xe9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 65) r6 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_memory_map_weights.blockAddr code 14) (fall := place_memory_map_weights.blockAddr code 15) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b15_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 143) (movR64M64Effect (π.pc code 143) 10 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 143) (ForAllInputs (DataLoadPre (π.pc code 143) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 143) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 143) 10 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b15_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 15)) (place_memory_map_weights.pc code 143)
      [0x4C, 0x8B, 0x54, 0x24, 0x08] (o_b15_0 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 144) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 143) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 143) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place_memory_map_weights.pc code 143) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 143) 10 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 10, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 143) 10 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x54, 0x24, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 143) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 143) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 144) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 144) (ForAllInputs (DataStorePre (π.pc code 144) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((π.pc code 144) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 144) 1 (.sib 12 none 0 (.d8 0x28))) (Reg.operands [.gpr 1, .gpr 12] [])) #v[1, 12]
    (.nil)

theorem instr_b15_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 144)
      [0x49, 0x89, 0x4C, 0x24, 0x28] (o_b15_1 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 145) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 144) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 144) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((place_memory_map_weights.pc code 144) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 144) 1 (.sib 12 none 0 (.d8 0x28)))
      [.gpr 1, .gpr 12] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 144) 1 (.sib 12 none 0 (.d8 0x28))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0x4C, 0x24, 0x28]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 144) 0x49 (by kernel_decide) 1 (.sib 12 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 144) 0x49 (by kernel_decide) 1 (.sib 12 none 0 (.d8 0x28)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 145) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b15_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 60 :=
  .letOp (n := 58) (.out (π.pc code 145) (addR64R64Effect (π.pc code 145) 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[14, 9]
    (.letOp (n := 59) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (addR64R64Effect (π.pc code 145) 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[14, 9]
    (.nil))

theorem instr_b15_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 145)
      [0x4D, 0x01, 0xCE] (o_b15_2 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 146) := by
  have f2 := (spec_4D01CE (place_memory_map_weights.pc code 145)).facts
  have r2 := (spec_4D01CE (place_memory_map_weights.pc code 145)).run cm blockCode
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 146) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 62 :=
  .letOp (n := 60) (.out (π.pc code 146) (movR64R64Effect (π.pc code 146) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (movR64R64Effect (π.pc code 146) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b15_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 146)
      [0x48, 0x89, 0xDF] (o_b15_3 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 147) := by
  have f3 := (spec_4889DF (place_memory_map_weights.pc code 146)).facts
  have r3 := (spec_4889DF (place_memory_map_weights.pc code 146)).run cm blockCode
  refine InstrStepOn.ofInside (n := 60) (InstrInsideOn.out (n := 60) f3 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 147) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 63 :=
  .letOp (n := 62) (.exec (π.pc code 147) (ForAllInputs (DataStorePre (π.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 147) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 147) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.nil)

theorem instr_b15_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 147)
      [0x48, 0x89, 0x74, 0x24, 0x48] (o_b15_4 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 148) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 147) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((place_memory_map_weights.pc code 147) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 147) 6 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 6, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 147) 6 (.sib 4 none 0 (.d8 0x48))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x74, 0x24, 0x48]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 147) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 147) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 62) (InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 148) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b15_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 148) (imulR64R64Effect (π.pc code 148) 4 10 9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 9] []) (.reg (.gpr 10))) #v[55, 9]
    (.letOp (n := 64) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (imulR64R64Effect (π.pc code 148) 4 10 9) (Reg.operands [.gpr 10, .gpr 9] [])) #v[55, 9]
    (.nil))

theorem instr_b15_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 148)
      [0x4D, 0x0F, 0xAF, 0xD1] (o_b15_5 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 149) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 148) (fun s => s.RIP = (place_memory_map_weights.pc code 148)) (imulR64R64Effect (place_memory_map_weights.pc code 148) 4 10 9)
      [.gpr 10, .gpr 9] [] [.reg 10, .flags, .rip] :=
    ((imulR64R64Effect_footprint (place_memory_map_weights.pc code 148) 4 10 9).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x0F, 0xAF, 0xD1]) f5
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_effect_step (place_memory_map_weights.pc code 148) 0x4d (by kernel_decide) 0xd1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_effect_exact (place_memory_map_weights.pc code 148) 0x4d (by kernel_decide) 0xd1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 149) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 149) (ForAllInputs (DataStorePre (π.pc code 149) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 149) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 149) 8 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.nil)

theorem instr_b15_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 149)
      [0x4C, 0x89, 0x44, 0x24, 0x40] (o_b15_6 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 150) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 149) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 149) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_memory_map_weights.pc code 149) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 149) 8 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 8, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 149) 8 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x44, 0x24, 0x40]) f6
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 149) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 149) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 150) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b15_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 67 :=
  .letOp (n := 66) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 150) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 150) 9 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.nil)

theorem instr_b15_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 150)
      [0x4C, 0x89, 0x4C, 0x24, 0x38] (o_b15_7 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 151) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 150) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 150) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((place_memory_map_weights.pc code 150) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 150) 9 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 150) 9 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x4C, 0x24, 0x38]) f7
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 150) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 150) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 66) (InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 151) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b15_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 151) (addR64R64Effect (π.pc code 151) 14 10) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 10] []) (.reg (.gpr 14))) #v[58, 63]
    (.letOp (n := 68) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (addR64R64Effect (π.pc code 151) 14 10) (Reg.operands [.gpr 14, .gpr 10] [])) #v[58, 63]
    (.nil))

theorem instr_b15_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 151)
      [0x4D, 0x01, 0xD6] (o_b15_8 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 152) := by
  have f8 := (spec_4D01D6 (place_memory_map_weights.pc code 151)).facts
  have r8 := (spec_4D01D6 (place_memory_map_weights.pc code 151)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f8 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 152) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b15_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 70 :=
  .letOp (n := 69) (.exec (π.pc code 152) (ForAllInputs (DataStorePre (π.pc code 152) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 152) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 152) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[63, 4]
    (.nil)

theorem instr_b15_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 152)
      [0x4C, 0x89, 0x54, 0x24, 0x10] (o_b15_9 place_memory_map_weights)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 153) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 152) (ForAllInputs (DataStorePre (place_memory_map_weights.pc code 152) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_memory_map_weights.pc code 152) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_memory_map_weights.pc code 152) 10 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 10, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_memory_map_weights.pc code 152) 10 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x54, 0x24, 0x10]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_memory_map_weights.pc code 152) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_memory_map_weights.pc code 152) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 69) (InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 153) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b15 (π : Placement) : Body LinuxUser.KernelData 70 :=
  .letOp (n := 70) (.out (π.pc code 153) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 154)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 153) (ForAllInputs (DataPushPre (π.pc code 153))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 154)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 154⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 70), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 72) }))))

theorem last_b15 (cm blockCode : CodeMap) :
    InstrLast (n := 70) engineMachine cm blockCode (ReachedV engineMachine cm code place_memory_map_weights ctx (ir place_memory_map_weights)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 153)
      [0xE8, 0xB6, 0x46, 0x00, 0x00] (t_b15 place_memory_map_weights) := by
  have f10 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 153) (ForAllInputs (DataPushPre (place_memory_map_weights.pc code 153))) (callEffect (fun _ => (place_memory_map_weights.sym "malloc")) (place_memory_map_weights.pc code 154))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place_memory_map_weights.pc code 153) (place_memory_map_weights.sym "malloc") (place_memory_map_weights.pc code 154)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r10 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xB6, 0x46, 0x00, 0x00]) f10
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place_memory_map_weights.pc code 153) 0x46b6 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place_memory_map_weights.pc code 153) 0x46b6 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 70) (InstrLastInside.out (n := 70) f10 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 71) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 70), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.sym "malloc") f10 r10 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 72) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def o_b16_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 154) (movR64M64Effect (π.pc code 154) 10 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataLoadPre (π.pc code 154) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 154) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 154) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b16_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 16)) (place_memory_map_weights.pc code 154)
      [0x4C, 0x8B, 0x54, 0x24, 0x10] (o_b16_0 place_memory_map_weights)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 155) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 154) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 154) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_memory_map_weights.pc code 154) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 154) 10 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 10, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 154) 10 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x54, 0x24, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 154) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 154) 0x4c (by kernel_decide) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 10)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 155) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 155) (movR64M64Effect (π.pc code 155) 6 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 155) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 155) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b16_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 155)
      [0x48, 0x8B, 0x74, 0x24, 0x48] (o_b16_1 place_memory_map_weights)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 156) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 155) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 155) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((place_memory_map_weights.pc code 155) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 155) 6 (.sib 4 none 0 (.d8 0x48)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 155) 6 (.sib 4 none 0 (.d8 0x48))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x74, 0x24, 0x48]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 155) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 155) 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d8 0x48)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 156) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 156) (movR64R64Effect (π.pc code 156) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (movR64R64Effect (π.pc code 156) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b16_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (6, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 156)
      [0x4C, 0x89, 0xF1] (o_b16_2 place_memory_map_weights)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 157) := by
  have f2 := (spec_4C89F1 (place_memory_map_weights.pc code 156)).facts
  have r2 := (spec_4C89F1 (place_memory_map_weights.pc code 156)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 157) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 157) (movR64M64Effect (π.pc code 157) 9 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 157) (ForAllInputs (DataLoadPre (π.pc code 157) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 157) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 157) 9 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b16_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 157)
      [0x4C, 0x8B, 0x4C, 0x24, 0x38] (o_b16_3 place_memory_map_weights)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 61), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 158) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 157) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 157) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((place_memory_map_weights.pc code 157) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 157) 9 (.sib 4 none 0 (.d8 0x38)))
      [.gpr 4] [] [.reg 9, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 157) 9 (.sib 4 none 0 (.d8 0x38))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x4C, 0x24, 0x38]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 157) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 157) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x38)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 61), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 158) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 158) (movR64M64Effect (π.pc code 158) 8 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 158) (ForAllInputs (DataLoadPre (π.pc code 158) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 158) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 158) 8 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b16_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (9, 61), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 158)
      [0x4C, 0x8B, 0x44, 0x24, 0x40] (o_b16_4 place_memory_map_weights)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 63), (9, 61), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 159) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 158) (ForAllInputs (DataLoadPre (place_memory_map_weights.pc code 158) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((place_memory_map_weights.pc code 158) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_memory_map_weights.pc code 158) 8 (.sib 4 none 0 (.d8 0x40)))
      [.gpr 4] [] [.reg 8, .rip] :=
    ((movR64M64Effect_footprint (place_memory_map_weights.pc code 158) 8 (.sib 4 none 0 (.d8 0x40))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x44, 0x24, 0x40]) f4
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_memory_map_weights.pc code 158) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_memory_map_weights.pc code 158) 0x4c (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x40)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 63), (9, 61), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 159) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b16_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 159) (movR64R64Effect (π.pc code 159) 11 0) (EffectPart.reads (.reg (.gpr 11)) [.gpr 0] []) (.reg (.gpr 11))) #v[0]
    (.letOp (n := 66) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR64R64Effect (π.pc code 159) 11 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b16_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 63), (9, 61), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 159)
      [0x49, 0x89, 0xC3] (o_b16_5 place_memory_map_weights)
      rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 63), (9, 61), (10, 55), (11, 65), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_memory_map_weights.pc code 160) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_memory_map_weights.pc code 159) (fun s => s.RIP = (place_memory_map_weights.pc code 159)) (movR64R64Effect (place_memory_map_weights.pc code 159) 11 0)
      [.gpr 0] [] [.reg 11, .rip] :=
    ((movR64R64Effect_footprint (place_memory_map_weights.pc code 159) 11 0).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x49, 0x89, 0xC3]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_memory_map_weights.pc code 159) 0x49 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_memory_map_weights.pc code 159) 0x49 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 11)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 59), (3, 3), (4, 4), (5, 5), (6, 57), (8, 63), (9, 61), (10, 55), (11, 65), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_memory_map_weights.pc code 160) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.memory_map_weights
