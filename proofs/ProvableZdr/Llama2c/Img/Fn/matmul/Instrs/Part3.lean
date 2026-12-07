/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.matmul
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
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
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Paddd
import X86Proofs.Lift.Generated.Footprints.Pcmpgtb
import X86Proofs.Lift.Generated.Footprints.Pcmpgtw
import X86Proofs.Lift.Generated.Footprints.Pmaddwd
import X86Proofs.Lift.Generated.Footprints.Pmullw
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Pshufd
import X86Proofs.Lift.Generated.Footprints.Psrldq
import X86Proofs.Lift.Generated.Footprints.Psrlq
import X86Proofs.Lift.Generated.Footprints.Punpckhbw
import X86Proofs.Lift.Generated.Footprints.Punpcklbw
import X86Proofs.Lift.Generated.Footprints.Punpcklwd
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Sections
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.matmul

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

private theorem spec_4D63F6 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x63, 0xF6] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 14 14)
      [.gpr 14] [] [.reg 14, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x4d (by kernel_decide) 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x4d (by kernel_decide) 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 14 14).facts pre_rip)

private theorem spec_470FBE0C0B (p : BitVec 64) :
    EngineSpec p [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s (p + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect p 5 9 (.sib 11 (some 9) 0 .none))
      [.gpr 11, .gpr 9] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x47, 0x0F, 0xBE, 0x0C, 0x0B]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsx_r32_m8_rex_effect_step_data p 0x47 (by kernel_decide) 1 (.sib 11 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsx_r32_m8_rex_effect_exact_data p 0x47 (by kernel_decide) 1 (.sib 11 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxR32M8Effect_footprint p 5 9 (.sib 11 (some 9) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_470FBE3432 (p : BitVec 64) :
    EngineSpec p [0x47, 0x0F, 0xBE, 0x34, 0x32] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 10 (some 14) 0 .none) s (p + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect p 5 14 (.sib 10 (some 14) 0 .none))
      [.gpr 10, .gpr 14] [] [.reg 14, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x47, 0x0F, 0xBE, 0x34, 0x32]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsx_r32_m8_rex_effect_step_data p 0x47 (by kernel_decide) 6 (.sib 10 (some 14) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsx_r32_m8_rex_effect_exact_data p 0x47 (by kernel_decide) 6 (.sib 10 (some 14) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxR32M8Effect_footprint p 5 14 (.sib 10 (some 14) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4401C9 (p : BitVec 64) :
    EngineSpec p [0x44, 0x01, 0xC9] (fun s => s.RIP = p) (addR32R32Effect p 3 1 9)
      [.gpr 1, .gpr 9] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x01, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step p 0x44 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact p 0x44 0xc9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32R32Effect_footprint p 3 1 9).facts pre_rip)

private theorem spec_4D63C9 (p : BitVec 64) :
    EngineSpec p [0x4D, 0x63, 0xC9] (fun s => s.RIP = p) (movsxdR64R32Effect p 3 9 9)
      [.gpr 9] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4D, 0x63, 0xC9]) ?f
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step p 0x4d (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact p 0x4d (by kernel_decide) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxdR64R32Effect_footprint p 3 9 9).facts pre_rip)

private theorem spec_450FAFF1 (p : BitVec 64) :
    EngineSpec p [0x45, 0x0F, 0xAF, 0xF1] (fun s => s.RIP = p) (imulR32R32Effect p 4 14 9)
      [.gpr 14, .gpr 9] [] [.reg 14, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x0F, 0xAF, 0xF1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_rex_effect_step p 0x45 (by kernel_decide) 0xf1 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_rex_effect_exact p 0x45 (by kernel_decide) 0xf1 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((imulR32R32Effect_footprint p 4 14 9).facts pre_rip)

private theorem spec_4401F1 (p : BitVec 64) :
    EngineSpec p [0x44, 0x01, 0xF1] (fun s => s.RIP = p) (addR32R32Effect p 3 1 14)
      [.gpr 1, .gpr 14] [] [.reg 1, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x01, 0xF1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step p 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact p 0x44 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32R32Effect_footprint p 3 1 14).facts pre_rip)

private theorem spec_4439CE (p : BitVec 64) :
    EngineSpec p [0x44, 0x39, 0xCE] (fun s => s.RIP = p) (cmpR32R32Effect p 3 6 9)
      [.gpr 6, .gpr 9] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x39, 0xCE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step p 0x44 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact p 0x44 0xce (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR32R32Effect_footprint p 3 6 9).facts pre_rip)

private theorem spec_468D340F (p : BitVec 64) :
    EngineSpec p [0x46, 0x8D, 0x34, 0x0F] (fun s => s.RIP = p) (leaR32Effect p 4 14 (.sib 7 (some 9) 0 .none))
      [.gpr 7, .gpr 9] [] [.reg 14, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x46, 0x8D, 0x34, 0x0F]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x46 (by kernel_decide) 6 (.sib 7 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x46 (by kernel_decide) 6 (.sib 7 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 4 14 (.sib 7 (some 9) 0 .none)).facts pre_rip)

private theorem spec_4101C1 (p : BitVec 64) :
    EngineSpec p [0x41, 0x01, 0xC1] (fun s => s.RIP = p) (addR32R32Effect p 3 9 0)
      [.gpr 9, .gpr 0] [] [.reg 9, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x01, 0xC1]) ?f
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step p 0x41 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact p 0x41 0xc1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((addR32R32Effect_footprint p 3 9 0).facts pre_rip)

private theorem spec_470FBE0C0A (p : BitVec 64) :
    EngineSpec p [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s (p + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect p 5 9 (.sib 10 (some 9) 0 .none))
      [.gpr 10, .gpr 9] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x47, 0x0F, 0xBE, 0x0C, 0x0A]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsx_r32_m8_rex_effect_step_data p 0x47 (by kernel_decide) 1 (.sib 10 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsx_r32_m8_rex_effect_exact_data p 0x47 (by kernel_decide) 1 (.sib 10 (some 9) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxR32M8Effect_footprint p 5 9 (.sib 10 (some 9) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_470FBE3433 (p : BitVec 64) :
    EngineSpec p [0x47, 0x0F, 0xBE, 0x34, 0x33] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s (p + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect p 5 14 (.sib 11 (some 14) 0 .none))
      [.gpr 11, .gpr 14] [] [.reg 14, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x47, 0x0F, 0xBE, 0x34, 0x33]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsx_r32_m8_rex_effect_step_data p 0x47 (by kernel_decide) 6 (.sib 11 (some 14) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsx_r32_m8_rex_effect_exact_data p 0x47 (by kernel_decide) 6 (.sib 11 (some 14) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movsxR32M8Effect_footprint p 5 14 (.sib 11 (some 14) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_448D0C17 (p : BitVec 64) :
    EngineSpec p [0x44, 0x8D, 0x0C, 0x17] (fun s => s.RIP = p) (leaR32Effect p 4 9 (.sib 7 (some 2) 0 .none))
      [.gpr 7, .gpr 2] [] [.reg 9, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x0C, 0x17]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step p 0x44 (by kernel_decide) 1 (.sib 7 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact p 0x44 (by kernel_decide) 1 (.sib 7 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR32Effect_footprint p 4 9 (.sib 7 (some 2) 0 .none)).facts pre_rip)

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_99 (p : BitVec 64) :
    EngineSpec p [0x99] (fun s => s.RIP = p) (cdqEffect p 1)
      [.gpr 0] [] [.reg 2, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x99]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdq_effect_step p) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdq_effect_exact p) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqEffect_footprint p 1).facts pre_rip)

private theorem spec_F7FE (p : BitVec 64) :
    EngineSpec p [0xF7, 0xFE] (DivPre (fun s => s.RIP = p) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 6 : Operand 32).read s))) (idivR32Effect p 2 6)
      [.gpr 6, .gpr 2, .gpr 0] [] [.reg 2, .reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xFE]) ?f
    (fun tsc pf => (StepEffectAt.of_model (idiv_r32_effect_step p 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (idiv_r32_effect_exact p 0xfe (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((idivR32Effect_footprint p 2 6).facts (DivPre.of_stateOf pre_rip (by lift_reads)))

noncomputable def o_b17_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 160) (movsxdR64R32Effect (π.pc code 160) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (movsxdR64R32Effect (π.pc code 160) 3 14 14) (Reg.operands [.gpr 14] [])) #v[57]
    (.nil))

theorem instr_b17_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 160)
      [0x4D, 0x63, 0xF6] (o_b17_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 161) := by
  have f3 := (spec_4D63F6 (place_matmul.pc code 160)).facts
  have r3 := (spec_4D63F6 (place_matmul.pc code 160)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 161) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 161) (movsxR32M8Effect (π.pc code 161) 5 9 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 9] []) (.reg (.gpr 9))) #v[11, 59]
    (.letOp (n := 64) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s ((π.pc code 161) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 161) 5 9 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 59]
    (.nil))

theorem instr_b17_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 161)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (o_b17_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 162) := by
  have f4 := (spec_470FBE0C0B (place_matmul.pc code 161)).facts
  have r4 := (spec_470FBE0C0B (place_matmul.pc code 161)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 162) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 162) (movsxR32M8Effect (π.pc code 162) 5 14 (.sib 10 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 10, .gpr 14] []) (.reg (.gpr 14))) #v[10, 61]
    (.letOp (n := 66) (.exec (π.pc code 162) (ForAllInputs (DataLoadPre (π.pc code 162) (fun s => AddrMode.addr (.sib 10 (some 14) 0 .none) s ((π.pc code 162) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 162) 5 14 (.sib 10 (some 14) 0 .none)) (Reg.operands [.gpr 10, .gpr 14] [])) #v[10, 61]
    (.nil))

theorem instr_b17_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 162)
      [0x47, 0x0F, 0xBE, 0x34, 0x32] (o_b17_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 163) := by
  have f5 := (spec_470FBE3432 (place_matmul.pc code 162)).facts
  have r5 := (spec_470FBE3432 (place_matmul.pc code 162)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 163) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 163) (imulR32R32Effect (π.pc code 163) 4 9 14) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 14] []) (.reg (.gpr 9))) #v[63, 65]
    (.letOp (n := 68) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (imulR32R32Effect (π.pc code 163) 4 9 14) (Reg.operands [.gpr 9, .gpr 14] [])) #v[63, 65]
    (.nil))

theorem instr_b17_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 163)
      [0x45, 0x0F, 0xAF, 0xCE] (o_b17_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 164) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 163) (fun s => s.RIP = (place_matmul.pc code 163)) (imulR32R32Effect (place_matmul.pc code 163) 4 9 14)
      [.gpr 9, .gpr 14] [] [.reg 9, .flags, .rip] :=
    ((imulR32R32Effect_footprint (place_matmul.pc code 163) 4 9 14).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x0F, 0xAF, 0xCE]) f6
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_rex_effect_step (place_matmul.pc code 163) 0x45 (by kernel_decide) 0xce (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_rex_effect_exact (place_matmul.pc code 163) 0x45 (by kernel_decide) 0xce (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 164) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 164) (addR32R32Effect (π.pc code 164) 3 1 9) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 9] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 70) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (addR32R32Effect (π.pc code 164) 3 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[1, 67]
    (.nil))

theorem instr_b17_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 164)
      [0x44, 0x01, 0xC9] (o_b17_7 place_matmul)
      rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 165) := by
  have f7 := (spec_4401C9 (place_matmul.pc code 164)).facts
  have r7 := (spec_4401C9 (place_matmul.pc code 164)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 165) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 165) (leaR32Effect (π.pc code 165) 4 9 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 72) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (leaR32Effect (π.pc code 165) 4 9 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b17_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 165)
      [0x44, 0x8D, 0x4A, 0x01] (o_b17_8 place_matmul)
      rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 166) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 165) (fun s => s.RIP = (place_matmul.pc code 165)) (leaR32Effect (place_matmul.pc code 165) 4 9 (.base 2 (.d8 0x1)))
      [.gpr 2] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 165) 4 9 (.base 2 (.d8 0x1))).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x4A, 0x01]) f8
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 165) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 165) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 166) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b17_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 76 :=
  .letOp (n := 73) (.out (π.pc code 166) (cmpR32R32Effect (π.pc code 166) 3 9 6) (EffectPart.reads (.flag .SF) [.gpr 9, .gpr 6] []) (.flag .SF)) #v[71, 6]
    (.letOp (n := 74) (.out (π.pc code 166) (cmpR32R32Effect (π.pc code 166) 3 9 6) (EffectPart.reads (.flag .OF) [.gpr 9, .gpr 6] []) (.flag .OF)) #v[71, 6]
    (.letOp (n := 75) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (cmpR32R32Effect (π.pc code 166) 3 9 6) (Reg.operands [.gpr 9, .gpr 6] [])) #v[71, 6]
    (.nil)))

theorem instr_b17_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 166)
      [0x41, 0x39, 0xF1] (o_b17_9 place_matmul)
      rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 167) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 166) (fun s => s.RIP = (place_matmul.pc code 166)) (cmpR32R32Effect (place_matmul.pc code 166) 3 9 6)
      [.gpr 9, .gpr 6] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_matmul.pc code 166) 3 9 6).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x39, 0xF1]) f9
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step (place_matmul.pc code 166) 0x41 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact (place_matmul.pc code 166) 0x41 0xf1 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 75) (ρ' := rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 167) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b17 (_π : Placement) : Body LinuxUser.KernelData 76 :=
  .letOp (n := 76) (.pure (condOp 13)) #v[73, 74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 24, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩))

theorem last_b17 (cm blockCode : CodeMap) :
    InstrLast (n := 76) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 69), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 71), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (20, 73), (21, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 167)
      [0x0F, 0x8D, 0xE6, 0x00, 0x00, 0x00] (t_b17 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8D, 0xE6, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 167) 13 0xe6))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 167) 13 0xe6))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 76) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 18) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b18_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 168) (leaR32Effect (π.pc code 168) 4 14 (.sib 9 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 9, .gpr 0] []) (.reg (.gpr 14))) #v[9, 0]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (leaR32Effect (π.pc code 168) 4 14 (.sib 9 (some 0) 0 .none)) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.nil))

theorem instr_b18_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 18)) (place_matmul.pc code 168)
      [0x45, 0x8D, 0x34, 0x01] (o_b18_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 169) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 168) (fun s => s.RIP = (place_matmul.pc code 168)) (leaR32Effect (place_matmul.pc code 168) 4 14 (.sib 9 (some 0) 0 .none))
      [.gpr 9, .gpr 0] [] [.reg 14, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 168) 4 14 (.sib 9 (some 0) 0 .none)).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x8D, 0x34, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 168) 0x45 (by kernel_decide) 6 (.sib 9 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 168) 0x45 (by kernel_decide) 6 (.sib 9 (some 0) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 169) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 169) (addR32R32Effect (π.pc code 169) 3 9 7) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 7] []) (.reg (.gpr 9))) #v[9, 7]
    (.letOp (n := 58) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (addR32R32Effect (π.pc code 169) 3 9 7) (Reg.operands [.gpr 9, .gpr 7] [])) #v[9, 7]
    (.nil))

theorem instr_b18_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 169)
      [0x41, 0x01, 0xF9] (o_b18_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 170) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 169) (fun s => s.RIP = (place_matmul.pc code 169)) (addR32R32Effect (place_matmul.pc code 169) 3 9 7)
      [.gpr 9, .gpr 7] [] [.reg 9, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_matmul.pc code 169) 3 9 7).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x01, 0xF9]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_rex_effect_step (place_matmul.pc code 169) 0x41 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_rex_effect_exact (place_matmul.pc code 169) 0x41 0xf9 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 170) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 170) (movsxdR64R32Effect (π.pc code 170) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (movsxdR64R32Effect (π.pc code 170) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.nil))

theorem instr_b18_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 170)
      [0x4D, 0x63, 0xF6] (o_b18_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 171) := by
  have f2 := (spec_4D63F6 (place_matmul.pc code 170)).facts
  have r2 := (spec_4D63F6 (place_matmul.pc code 170)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 171) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 171) (movsxdR64R32Effect (π.pc code 171) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (movsxdR64R32Effect (π.pc code 171) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.nil))

theorem instr_b18_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 171)
      [0x4D, 0x63, 0xC9] (o_b18_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 172) := by
  have f3 := (spec_4D63C9 (place_matmul.pc code 171)).facts
  have r3 := (spec_4D63C9 (place_matmul.pc code 171)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 172) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 172) (movsxR32M8Effect (π.pc code 172) 5 9 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 9] []) (.reg (.gpr 9))) #v[11, 61]
    (.letOp (n := 64) (.exec (π.pc code 172) (ForAllInputs (DataLoadPre (π.pc code 172) (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s ((π.pc code 172) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 172) 5 9 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 61]
    (.nil))

theorem instr_b18_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 172)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (o_b18_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 173) := by
  have f4 := (spec_470FBE0C0B (place_matmul.pc code 172)).facts
  have r4 := (spec_470FBE0C0B (place_matmul.pc code 172)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 173) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 173) (movsxR32M8Effect (π.pc code 173) 5 14 (.sib 10 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 10, .gpr 14] []) (.reg (.gpr 14))) #v[10, 59]
    (.letOp (n := 66) (.exec (π.pc code 173) (ForAllInputs (DataLoadPre (π.pc code 173) (fun s => AddrMode.addr (.sib 10 (some 14) 0 .none) s ((π.pc code 173) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 173) 5 14 (.sib 10 (some 14) 0 .none)) (Reg.operands [.gpr 10, .gpr 14] [])) #v[10, 59]
    (.nil))

theorem instr_b18_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 173)
      [0x47, 0x0F, 0xBE, 0x34, 0x32] (o_b18_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 174) := by
  have f5 := (spec_470FBE3432 (place_matmul.pc code 173)).facts
  have r5 := (spec_470FBE3432 (place_matmul.pc code 173)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 174) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 174) (imulR32R32Effect (π.pc code 174) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (imulR32R32Effect (π.pc code 174) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.nil))

theorem instr_b18_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 174)
      [0x45, 0x0F, 0xAF, 0xF1] (o_b18_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 175) := by
  have f6 := (spec_450FAFF1 (place_matmul.pc code 174)).facts
  have r6 := (spec_450FAFF1 (place_matmul.pc code 174)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 175) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 175) (leaR32Effect (π.pc code 175) 4 9 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (leaR32Effect (π.pc code 175) 4 9 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b18_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 175)
      [0x44, 0x8D, 0x4A, 0x02] (o_b18_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 176) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 175) (fun s => s.RIP = (place_matmul.pc code 175)) (leaR32Effect (place_matmul.pc code 175) 4 9 (.base 2 (.d8 0x2)))
      [.gpr 2] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 175) 4 9 (.base 2 (.d8 0x2))).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x4A, 0x02]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 175) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 175) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x2)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 176) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 176) (addR32R32Effect (π.pc code 176) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (addR32R32Effect (π.pc code 176) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.nil))

theorem instr_b18_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 176)
      [0x44, 0x01, 0xF1] (o_b18_8 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 177) := by
  have f8 := (spec_4401F1 (place_matmul.pc code 176)).facts
  have r8 := (spec_4401F1 (place_matmul.pc code 176)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 177) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b18_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 77 :=
  .letOp (n := 73) (.out (π.pc code 177) (cmpR32R32Effect (π.pc code 177) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 177) (cmpR32R32Effect (π.pc code 177) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 177) (cmpR32R32Effect (π.pc code 177) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (cmpR32R32Effect (π.pc code 177) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.nil))))

theorem instr_b18_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 177)
      [0x44, 0x39, 0xCE] (o_b18_9 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 178) := by
  have f9 := (spec_4439CE (place_matmul.pc code 177)).facts
  have r9 := (spec_4439CE (place_matmul.pc code 177)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 75) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 178) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b18 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))

theorem last_b18 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 178)
      [0x0F, 0x8E, 0xBB, 0x00, 0x00, 0x00] (t_b18 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0xBB, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 178) 14 0xbb))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 178) 14 0xbb))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 77) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 19) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b19_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 179) (leaR32Effect (π.pc code 179) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (leaR32Effect (π.pc code 179) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.nil))

theorem instr_b19_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 19)) (place_matmul.pc code 179)
      [0x46, 0x8D, 0x34, 0x0F] (o_b19_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 180) := by
  have f0 := (spec_468D340F (place_matmul.pc code 179)).facts
  have r0 := (spec_468D340F (place_matmul.pc code 179)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 180) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 180) (addR32R32Effect (π.pc code 180) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (addR32R32Effect (π.pc code 180) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.nil))

theorem instr_b19_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 180)
      [0x41, 0x01, 0xC1] (o_b19_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 181) := by
  have f1 := (spec_4101C1 (place_matmul.pc code 180)).facts
  have r1 := (spec_4101C1 (place_matmul.pc code 180)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 181) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 181) (movsxdR64R32Effect (π.pc code 181) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movsxdR64R32Effect (π.pc code 181) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.nil))

theorem instr_b19_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 181)
      [0x4D, 0x63, 0xF6] (o_b19_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 182) := by
  have f2 := (spec_4D63F6 (place_matmul.pc code 181)).facts
  have r2 := (spec_4D63F6 (place_matmul.pc code 181)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 182) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 182) (movsxdR64R32Effect (π.pc code 182) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movsxdR64R32Effect (π.pc code 182) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.nil))

theorem instr_b19_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 182)
      [0x4D, 0x63, 0xC9] (o_b19_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 183) := by
  have f3 := (spec_4D63C9 (place_matmul.pc code 182)).facts
  have r3 := (spec_4D63C9 (place_matmul.pc code 182)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 183) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 183) (movsxR32M8Effect (π.pc code 183) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 61]
    (.letOp (n := 64) (.exec (π.pc code 183) (ForAllInputs (DataLoadPre (π.pc code 183) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 183) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 183) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 61]
    (.nil))

theorem instr_b19_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 183)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b19_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 184) := by
  have f4 := (spec_470FBE0C0A (place_matmul.pc code 183)).facts
  have r4 := (spec_470FBE0C0A (place_matmul.pc code 183)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 184) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 184) (movsxR32M8Effect (π.pc code 184) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 59]
    (.letOp (n := 66) (.exec (π.pc code 184) (ForAllInputs (DataLoadPre (π.pc code 184) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 184) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 184) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 59]
    (.nil))

theorem instr_b19_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 184)
      [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b19_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 185) := by
  have f5 := (spec_470FBE3433 (place_matmul.pc code 184)).facts
  have r5 := (spec_470FBE3433 (place_matmul.pc code 184)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 185) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 185) (imulR32R32Effect (π.pc code 185) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (imulR32R32Effect (π.pc code 185) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.nil))

theorem instr_b19_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 185)
      [0x45, 0x0F, 0xAF, 0xF1] (o_b19_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 186) := by
  have f6 := (spec_450FAFF1 (place_matmul.pc code 185)).facts
  have r6 := (spec_450FAFF1 (place_matmul.pc code 185)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 186) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 186) (leaR32Effect (π.pc code 186) 4 9 (.base 2 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (leaR32Effect (π.pc code 186) 4 9 (.base 2 (.d8 0x3))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b19_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 186)
      [0x44, 0x8D, 0x4A, 0x03] (o_b19_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 187) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 186) (fun s => s.RIP = (place_matmul.pc code 186)) (leaR32Effect (place_matmul.pc code 186) 4 9 (.base 2 (.d8 0x3)))
      [.gpr 2] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 186) 4 9 (.base 2 (.d8 0x3))).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x4A, 0x03]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 186) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 186) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x3)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 187) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 187) (addR32R32Effect (π.pc code 187) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (addR32R32Effect (π.pc code 187) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.nil))

theorem instr_b19_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 187)
      [0x44, 0x01, 0xF1] (o_b19_8 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 188) := by
  have f8 := (spec_4401F1 (place_matmul.pc code 187)).facts
  have r8 := (spec_4401F1 (place_matmul.pc code 187)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 188) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b19_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 77 :=
  .letOp (n := 73) (.out (π.pc code 188) (cmpR32R32Effect (π.pc code 188) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 188) (cmpR32R32Effect (π.pc code 188) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 188) (cmpR32R32Effect (π.pc code 188) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (cmpR32R32Effect (π.pc code 188) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.nil))))

theorem instr_b19_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 188)
      [0x44, 0x39, 0xCE] (o_b19_9 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 189) := by
  have f9 := (spec_4439CE (place_matmul.pc code 188)).facts
  have r9 := (spec_4439CE (place_matmul.pc code 188)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 75) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 189) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b19 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))

theorem last_b19 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 189)
      [0x0F, 0x8E, 0x90, 0x00, 0x00, 0x00] (t_b19 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8E, 0x90, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place_matmul.pc code 189) 14 0x90))
    (fun _ => (jcc_rel32_effect_exact (place_matmul.pc code 189) 14 0x90))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 77) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 20) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b20_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 190) (leaR32Effect (π.pc code 190) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR32Effect (π.pc code 190) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.nil))

theorem instr_b20_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 20)) (place_matmul.pc code 190)
      [0x46, 0x8D, 0x34, 0x0F] (o_b20_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 191) := by
  have f0 := (spec_468D340F (place_matmul.pc code 190)).facts
  have r0 := (spec_468D340F (place_matmul.pc code 190)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 191) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 191) (addR32R32Effect (π.pc code 191) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (addR32R32Effect (π.pc code 191) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.nil))

theorem instr_b20_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 191)
      [0x41, 0x01, 0xC1] (o_b20_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 192) := by
  have f1 := (spec_4101C1 (place_matmul.pc code 191)).facts
  have r1 := (spec_4101C1 (place_matmul.pc code 191)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 192) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 192) (movsxdR64R32Effect (π.pc code 192) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (movsxdR64R32Effect (π.pc code 192) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.nil))

theorem instr_b20_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 192)
      [0x4D, 0x63, 0xF6] (o_b20_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 193) := by
  have f2 := (spec_4D63F6 (place_matmul.pc code 192)).facts
  have r2 := (spec_4D63F6 (place_matmul.pc code 192)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 193) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 193) (movsxdR64R32Effect (π.pc code 193) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (movsxdR64R32Effect (π.pc code 193) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.nil))

theorem instr_b20_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 193)
      [0x4D, 0x63, 0xC9] (o_b20_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 194) := by
  have f3 := (spec_4D63C9 (place_matmul.pc code 193)).facts
  have r3 := (spec_4D63C9 (place_matmul.pc code 193)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 194) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 194) (movsxR32M8Effect (π.pc code 194) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 61]
    (.letOp (n := 64) (.exec (π.pc code 194) (ForAllInputs (DataLoadPre (π.pc code 194) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 194) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 194) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 61]
    (.nil))

theorem instr_b20_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 194)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b20_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 195) := by
  have f4 := (spec_470FBE0C0A (place_matmul.pc code 194)).facts
  have r4 := (spec_470FBE0C0A (place_matmul.pc code 194)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 195) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 195) (movsxR32M8Effect (π.pc code 195) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 59]
    (.letOp (n := 66) (.exec (π.pc code 195) (ForAllInputs (DataLoadPre (π.pc code 195) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 195) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 195) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 59]
    (.nil))

theorem instr_b20_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 195)
      [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b20_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 196) := by
  have f5 := (spec_470FBE3433 (place_matmul.pc code 195)).facts
  have r5 := (spec_470FBE3433 (place_matmul.pc code 195)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 196) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 196) (imulR32R32Effect (π.pc code 196) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (imulR32R32Effect (π.pc code 196) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.nil))

theorem instr_b20_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 196)
      [0x45, 0x0F, 0xAF, 0xF1] (o_b20_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 197) := by
  have f6 := (spec_450FAFF1 (place_matmul.pc code 196)).facts
  have r6 := (spec_450FAFF1 (place_matmul.pc code 196)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 197) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 197) (leaR32Effect (π.pc code 197) 4 9 (.base 2 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (leaR32Effect (π.pc code 197) 4 9 (.base 2 (.d8 0x4))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b20_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 197)
      [0x44, 0x8D, 0x4A, 0x04] (o_b20_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 198) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 197) (fun s => s.RIP = (place_matmul.pc code 197)) (leaR32Effect (place_matmul.pc code 197) 4 9 (.base 2 (.d8 0x4)))
      [.gpr 2] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 197) 4 9 (.base 2 (.d8 0x4))).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x4A, 0x04]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 197) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 197) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x4)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 198) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 198) (addR32R32Effect (π.pc code 198) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (addR32R32Effect (π.pc code 198) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.nil))

theorem instr_b20_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 198)
      [0x44, 0x01, 0xF1] (o_b20_8 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 199) := by
  have f8 := (spec_4401F1 (place_matmul.pc code 198)).facts
  have r8 := (spec_4401F1 (place_matmul.pc code 198)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 199) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b20_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 77 :=
  .letOp (n := 73) (.out (π.pc code 199) (cmpR32R32Effect (π.pc code 199) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 199) (cmpR32R32Effect (π.pc code 199) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 199) (cmpR32R32Effect (π.pc code 199) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (cmpR32R32Effect (π.pc code 199) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.nil))))

theorem instr_b20_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 199)
      [0x44, 0x39, 0xCE] (o_b20_9 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 200) := by
  have f9 := (spec_4439CE (place_matmul.pc code 199)).facts
  have r9 := (spec_4439CE (place_matmul.pc code 199)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 75) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 200) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b20 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))

theorem last_b20 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 200)
      [0x7E, 0x69] (t_b20 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x69])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 200) 14 0x69))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 200) 14 0x69))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 77) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 21) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b21_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 201) (leaR32Effect (π.pc code 201) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (leaR32Effect (π.pc code 201) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.nil))

theorem instr_b21_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 21)) (place_matmul.pc code 201)
      [0x46, 0x8D, 0x34, 0x0F] (o_b21_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 202) := by
  have f0 := (spec_468D340F (place_matmul.pc code 201)).facts
  have r0 := (spec_468D340F (place_matmul.pc code 201)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 202) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 202) (addR32R32Effect (π.pc code 202) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (addR32R32Effect (π.pc code 202) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.nil))

theorem instr_b21_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 202)
      [0x41, 0x01, 0xC1] (o_b21_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 203) := by
  have f1 := (spec_4101C1 (place_matmul.pc code 202)).facts
  have r1 := (spec_4101C1 (place_matmul.pc code 202)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 203) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 203) (movsxdR64R32Effect (π.pc code 203) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (movsxdR64R32Effect (π.pc code 203) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.nil))

theorem instr_b21_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 203)
      [0x4D, 0x63, 0xF6] (o_b21_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 204) := by
  have f2 := (spec_4D63F6 (place_matmul.pc code 203)).facts
  have r2 := (spec_4D63F6 (place_matmul.pc code 203)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 204) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 204) (movsxdR64R32Effect (π.pc code 204) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (movsxdR64R32Effect (π.pc code 204) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.nil))

theorem instr_b21_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 204)
      [0x4D, 0x63, 0xC9] (o_b21_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 205) := by
  have f3 := (spec_4D63C9 (place_matmul.pc code 204)).facts
  have r3 := (spec_4D63C9 (place_matmul.pc code 204)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 205) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 205) (movsxR32M8Effect (π.pc code 205) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 61]
    (.letOp (n := 64) (.exec (π.pc code 205) (ForAllInputs (DataLoadPre (π.pc code 205) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 205) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 205) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 61]
    (.nil))

theorem instr_b21_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 205)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b21_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 206) := by
  have f4 := (spec_470FBE0C0A (place_matmul.pc code 205)).facts
  have r4 := (spec_470FBE0C0A (place_matmul.pc code 205)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 206) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 206) (movsxR32M8Effect (π.pc code 206) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 59]
    (.letOp (n := 66) (.exec (π.pc code 206) (ForAllInputs (DataLoadPre (π.pc code 206) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 206) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 206) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 59]
    (.nil))

theorem instr_b21_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 206)
      [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b21_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 207) := by
  have f5 := (spec_470FBE3433 (place_matmul.pc code 206)).facts
  have r5 := (spec_470FBE3433 (place_matmul.pc code 206)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 207) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 207) (imulR32R32Effect (π.pc code 207) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (imulR32R32Effect (π.pc code 207) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 63]
    (.nil))

theorem instr_b21_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 207)
      [0x45, 0x0F, 0xAF, 0xF1] (o_b21_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 208) := by
  have f6 := (spec_450FAFF1 (place_matmul.pc code 207)).facts
  have r6 := (spec_450FAFF1 (place_matmul.pc code 207)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 208) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 208) (leaR32Effect (π.pc code 208) 4 9 (.base 2 (.d8 0x5))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (leaR32Effect (π.pc code 208) 4 9 (.base 2 (.d8 0x5))) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b21_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 208)
      [0x44, 0x8D, 0x4A, 0x05] (o_b21_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 209) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 208) (fun s => s.RIP = (place_matmul.pc code 208)) (leaR32Effect (place_matmul.pc code 208) 4 9 (.base 2 (.d8 0x5)))
      [.gpr 2] [] [.reg 9, .rip] :=
    ((leaR32Effect_footprint (place_matmul.pc code 208) 4 9 (.base 2 (.d8 0x5))).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8D, 0x4A, 0x05]) f7
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place_matmul.pc code 208) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place_matmul.pc code 208) 0x44 (by kernel_decide) 1 (.base 2 (.d8 0x5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 209) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 209) (addR32R32Effect (π.pc code 209) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 72) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (addR32R32Effect (π.pc code 209) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 67]
    (.nil))

theorem instr_b21_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 209)
      [0x44, 0x01, 0xF1] (o_b21_8 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 210) := by
  have f8 := (spec_4401F1 (place_matmul.pc code 209)).facts
  have r8 := (spec_4401F1 (place_matmul.pc code 209)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 210) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b21_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 77 :=
  .letOp (n := 73) (.out (π.pc code 210) (cmpR32R32Effect (π.pc code 210) 3 6 9) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 9] []) (.flag .ZF)) #v[6, 69]
    (.letOp (n := 74) (.out (π.pc code 210) (cmpR32R32Effect (π.pc code 210) 3 6 9) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 9] []) (.flag .SF)) #v[6, 69]
    (.letOp (n := 75) (.out (π.pc code 210) (cmpR32R32Effect (π.pc code 210) 3 6 9) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 9] []) (.flag .OF)) #v[6, 69]
    (.letOp (n := 76) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (cmpR32R32Effect (π.pc code 210) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 69]
    (.nil))))

theorem instr_b21_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 210)
      [0x44, 0x39, 0xCE] (o_b21_9 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 211) := by
  have f9 := (spec_4439CE (place_matmul.pc code 210)).facts
  have r9 := (spec_4439CE (place_matmul.pc code 210)).run cm blockCode
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 75) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 211) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b21 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))

theorem last_b21 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 71), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 211)
      [0x7E, 0x42] (t_b21 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x42])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 211) 14 0x42))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 211) 14 0x42))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 77) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 22) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b22_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 212) (leaR32Effect (π.pc code 212) 4 14 (.sib 7 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7, .gpr 9] []) (.reg (.gpr 14))) #v[7, 9]
    (.letOp (n := 56) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (leaR32Effect (π.pc code 212) 4 14 (.sib 7 (some 9) 0 .none)) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.nil))

theorem instr_b22_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 22)) (place_matmul.pc code 212)
      [0x46, 0x8D, 0x34, 0x0F] (o_b22_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 213) := by
  have f0 := (spec_468D340F (place_matmul.pc code 212)).facts
  have r0 := (spec_468D340F (place_matmul.pc code 212)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 213) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 213) (addR32R32Effect (π.pc code 213) 3 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[9, 0]
    (.letOp (n := 58) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (addR32R32Effect (π.pc code 213) 3 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.nil))

theorem instr_b22_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 213)
      [0x41, 0x01, 0xC1] (o_b22_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 214) := by
  have f1 := (spec_4101C1 (place_matmul.pc code 213)).facts
  have r1 := (spec_4101C1 (place_matmul.pc code 213)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 214) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 214) (addR32Imm8Effect (π.pc code 214) 3 2 0x6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (addR32Imm8Effect (π.pc code 214) 3 2 0x6) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b22_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 214)
      [0x83, 0xC2, 0x06] (o_b22_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 215) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 214) (fun s => s.RIP = (place_matmul.pc code 214)) (addR32Imm8Effect (place_matmul.pc code 214) 3 2 0x6)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place_matmul.pc code 214) 3 2 0x6).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xC2, 0x06]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_effect_step (place_matmul.pc code 214) 0xc2 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_effect_exact (place_matmul.pc code 214) 0xc2 0x6 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 215) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 215) (movsxdR64R32Effect (π.pc code 215) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (movsxdR64R32Effect (π.pc code 215) 3 14 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.nil))

theorem instr_b22_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 215)
      [0x4D, 0x63, 0xF6] (o_b22_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 216) := by
  have f3 := (spec_4D63F6 (place_matmul.pc code 215)).facts
  have r3 := (spec_4D63F6 (place_matmul.pc code 215)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 216) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 216) (movsxdR64R32Effect (π.pc code 216) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (movsxdR64R32Effect (π.pc code 216) 3 9 9) (Reg.operands [.gpr 9] [])) #v[57]
    (.nil))

theorem instr_b22_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 216)
      [0x4D, 0x63, 0xC9] (o_b22_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 217) := by
  have f4 := (spec_4D63C9 (place_matmul.pc code 216)).facts
  have r4 := (spec_4D63C9 (place_matmul.pc code 216)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 217) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 217) (movsxR32M8Effect (π.pc code 217) 5 14 (.sib 11 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 11, .gpr 14] []) (.reg (.gpr 14))) #v[11, 61]
    (.letOp (n := 66) (.exec (π.pc code 217) (ForAllInputs (DataLoadPre (π.pc code 217) (fun s => AddrMode.addr (.sib 11 (some 14) 0 .none) s ((π.pc code 217) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 217) 5 14 (.sib 11 (some 14) 0 .none)) (Reg.operands [.gpr 11, .gpr 14] [])) #v[11, 61]
    (.nil))

theorem instr_b22_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 217)
      [0x47, 0x0F, 0xBE, 0x34, 0x33] (o_b22_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 218) := by
  have f5 := (spec_470FBE3433 (place_matmul.pc code 217)).facts
  have r5 := (spec_470FBE3433 (place_matmul.pc code 217)).run cm blockCode
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 218) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 218) (movsxR32M8Effect (π.pc code 218) 5 9 (.sib 10 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10, .gpr 9] []) (.reg (.gpr 9))) #v[10, 63]
    (.letOp (n := 68) (.exec (π.pc code 218) (ForAllInputs (DataLoadPre (π.pc code 218) (fun s => AddrMode.addr (.sib 10 (some 9) 0 .none) s ((π.pc code 218) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 218) 5 9 (.sib 10 (some 9) 0 .none)) (Reg.operands [.gpr 10, .gpr 9] [])) #v[10, 63]
    (.nil))

theorem instr_b22_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 218)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0A] (o_b22_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 219) := by
  have f6 := (spec_470FBE0C0A (place_matmul.pc code 218)).facts
  have r6 := (spec_470FBE0C0A (place_matmul.pc code 218)).run cm blockCode
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 219) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 219) (imulR32R32Effect (π.pc code 219) 4 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[65, 67]
    (.letOp (n := 70) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (imulR32R32Effect (π.pc code 219) 4 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[65, 67]
    (.nil))

theorem instr_b22_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 219)
      [0x45, 0x0F, 0xAF, 0xF1] (o_b22_7 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 220) := by
  have f7 := (spec_450FAFF1 (place_matmul.pc code 219)).facts
  have r7 := (spec_450FAFF1 (place_matmul.pc code 219)).run cm blockCode
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f7 (.reg (.gpr 14)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 220) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 73 :=
  .letOp (n := 71) (.out (π.pc code 220) (addR32R32Effect (π.pc code 220) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 69]
    (.letOp (n := 72) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (addR32R32Effect (π.pc code 220) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 69]
    (.nil))

theorem instr_b22_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 220)
      [0x44, 0x01, 0xF1] (o_b22_8 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 221) := by
  have f8 := (spec_4401F1 (place_matmul.pc code 220)).facts
  have r8 := (spec_4401F1 (place_matmul.pc code 220)).run cm blockCode
  refine InstrStepOn.ofInside (n := 71) (InstrInsideOn.out (n := 71) f8 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 72) (ρ' := rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 221) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b22_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 73 77 :=
  .letOp (n := 73) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 2 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[6, 59]
    (.letOp (n := 74) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 2 6 2) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 2] []) (.flag .SF)) #v[6, 59]
    (.letOp (n := 75) (.out (π.pc code 221) (cmpR32R32Effect (π.pc code 221) 2 6 2) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 2] []) (.flag .OF)) #v[6, 59]
    (.letOp (n := 76) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (cmpR32R32Effect (π.pc code 221) 2 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 59]
    (.nil))))

theorem instr_b22_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 73) engineMachine cm blockCode rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 221)
      [0x39, 0xD6] (o_b22_9 place_matmul)
      rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 222) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 221) (fun s => s.RIP = (place_matmul.pc code 221)) (cmpR32R32Effect (place_matmul.pc code 221) 2 6 2)
      [.gpr 6, .gpr 2] [] [.flags, .rip] :=
    ((cmpR32R32Effect_footprint (place_matmul.pc code 221) 2 6 2).facts pre_rip)
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x39, 0xD6]) f9
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step (place_matmul.pc code 221) 0xd6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact (place_matmul.pc code 221) 0xd6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 73) (InstrInsideOn.out (n := 73) f9 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 74) f9 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 75) f9 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 222) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b22 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .letOp (n := 77) (.pure (condOp 14)) #v[73, 74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 24, RegMap.args [(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))

theorem last_b22 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 71), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (14, 69), (19, 73), (20, 74), (21, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 222)
      [0x7E, 0x1D] (t_b22 place_matmul) := by
  have r10 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7E, 0x1D])
    (fun _ => (jcc_rel8_effect_step (place_matmul.pc code 222) 14 0x1d))
    (fun _ => (jcc_rel8_effect_exact (place_matmul.pc code 222) 14 0x1d))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 77) r10 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place_matmul.blockAddr code 24) (fall := place_matmul.blockAddr code 23) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b23_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 223) (leaR32Effect (π.pc code 223) 4 9 (.sib 7 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7, .gpr 2] []) (.reg (.gpr 9))) #v[7, 2]
    (.letOp (n := 56) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (leaR32Effect (π.pc code 223) 4 9 (.sib 7 (some 2) 0 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.nil))

theorem instr_b23_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 23)) (place_matmul.pc code 223)
      [0x44, 0x8D, 0x0C, 0x17] (o_b23_0 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 224) := by
  have f0 := (spec_448D0C17 (place_matmul.pc code 223)).facts
  have r0 := (spec_448D0C17 (place_matmul.pc code 223)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 224) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 224) (addR32R32Effect (π.pc code 224) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[2, 0]
    (.letOp (n := 58) (.exec (π.pc code 224) (fun s => s.RIP = (π.pc code 224)) (addR32R32Effect (π.pc code 224) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.nil))

theorem instr_b23_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 224)
      [0x01, 0xC2] (o_b23_1 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 225) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 224) (fun s => s.RIP = (place_matmul.pc code 224)) (addR32R32Effect (place_matmul.pc code 224) 2 2 0)
      [.gpr 2, .gpr 0] [] [.reg 2, .flags, .rip] :=
    ((addR32R32Effect_footprint (place_matmul.pc code 224) 2 2 0).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x01, 0xC2]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r32_r32_effect_step (place_matmul.pc code 224) 0xc2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_r32_effect_exact (place_matmul.pc code 224) 0xc2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 225) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 225) (movsxdR64R32Effect (π.pc code 225) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (movsxdR64R32Effect (π.pc code 225) 3 9 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.nil))

theorem instr_b23_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 225)
      [0x4D, 0x63, 0xC9] (o_b23_2 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 226) := by
  have f2 := (spec_4D63C9 (place_matmul.pc code 225)).facts
  have r2 := (spec_4D63C9 (place_matmul.pc code 225)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 226) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 226) (movsxdR64R32Effect (π.pc code 226) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (movsxdR64R32Effect (π.pc code 226) 3 2 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.nil))

theorem instr_b23_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 226)
      [0x48, 0x63, 0xD2] (o_b23_3 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 227) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 226) (fun s => s.RIP = (place_matmul.pc code 226)) (movsxdR64R32Effect (place_matmul.pc code 226) 3 2 2)
      [.gpr 2] [] [.reg 2, .rip] :=
    ((movsxdR64R32Effect_footprint (place_matmul.pc code 226) 3 2 2).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x63, 0xD2]) f3
    (fun tsc pf => (StepEffectAt.of_model (movsxd_r64_r32_effect_step (place_matmul.pc code 226) 0x48 (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (movsxd_r64_r32_effect_exact (place_matmul.pc code 226) 0x48 (by kernel_decide) 0xd2 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 227) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 227) (movsxR32M8Effect (π.pc code 227) 5 9 (.sib 11 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 9] []) (.reg (.gpr 9))) #v[11, 59]
    (.letOp (n := 64) (.exec (π.pc code 227) (ForAllInputs (DataLoadPre (π.pc code 227) (fun s => AddrMode.addr (.sib 11 (some 9) 0 .none) s ((π.pc code 227) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 227) 5 9 (.sib 11 (some 9) 0 .none)) (Reg.operands [.gpr 11, .gpr 9] [])) #v[11, 59]
    (.nil))

theorem instr_b23_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 227)
      [0x47, 0x0F, 0xBE, 0x0C, 0x0B] (o_b23_4 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 228) := by
  have f4 := (spec_470FBE0C0B (place_matmul.pc code 227)).facts
  have r4 := (spec_470FBE0C0B (place_matmul.pc code 227)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 228) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 228) (movsxR32M8Effect (π.pc code 228) 5 2 (.sib 10 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10, .gpr 2] []) (.reg (.gpr 2))) #v[10, 61]
    (.letOp (n := 66) (.exec (π.pc code 228) (ForAllInputs (DataLoadPre (π.pc code 228) (fun s => AddrMode.addr (.sib 10 (some 2) 0 .none) s ((π.pc code 228) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 228) 5 2 (.sib 10 (some 2) 0 .none)) (Reg.operands [.gpr 10, .gpr 2] [])) #v[10, 61]
    (.nil))

theorem instr_b23_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 228)
      [0x41, 0x0F, 0xBE, 0x14, 0x12] (o_b23_5 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 229) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 228) (ForAllInputs (DataLoadPre (place_matmul.pc code 228) (fun s => AddrMode.addr (.sib 10 (some 2) 0 .none) s ((place_matmul.pc code 228) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (place_matmul.pc code 228) 5 2 (.sib 10 (some 2) 0 .none))
      [.gpr 10, .gpr 2] [] [.reg 2, .rip] :=
    ((movsxR32M8Effect_footprint (place_matmul.pc code 228) 5 2 (.sib 10 (some 2) 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0xBE, 0x14, 0x12]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsx_r32_m8_rex_effect_step_data (place_matmul.pc code 228) 0x41 (by kernel_decide) 2 (.sib 10 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsx_r32_m8_rex_effect_exact_data (place_matmul.pc code 228) 0x41 (by kernel_decide) 2 (.sib 10 (some 2) 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 229) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b23_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 229) (imulR32R32Effect (π.pc code 229) 4 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 2] []) (.reg (.gpr 9))) #v[63, 65]
    (.letOp (n := 68) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (imulR32R32Effect (π.pc code 229) 4 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[63, 65]
    (.nil))

theorem instr_b23_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 229)
      [0x44, 0x0F, 0xAF, 0xCA] (o_b23_6 place_matmul)
      rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 230) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 229) (fun s => s.RIP = (place_matmul.pc code 229)) (imulR32R32Effect (place_matmul.pc code 229) 4 9 2)
      [.gpr 9, .gpr 2] [] [.reg 9, .flags, .rip] :=
    ((imulR32R32Effect_footprint (place_matmul.pc code 229) 4 9 2).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x0F, 0xAF, 0xCA]) f6
    (fun tsc pf => (StepEffectAt.of_model (imul_r32_r32_rex_effect_step (place_matmul.pc code 229) 0x44 (by kernel_decide) 0xca (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (imul_r32_r32_rex_effect_exact (place_matmul.pc code 229) 0x44 (by kernel_decide) 0xca (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f6 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 230) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b23 (π : Placement) : Body LinuxUser.KernelData 69 :=
  .letOp (n := 69) (.out (π.pc code 230) (addR32R32Effect (π.pc code 230) 3 1 9) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 9] []) (.reg (.gpr 1))) #v[1, 67]
    (.letOp (n := 70) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (addR32R32Effect (π.pc code 230) 3 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[1, 67]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 69), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))

theorem last_b23 (cm blockCode : CodeMap) :
    InstrLast (n := 69) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 230)
      [0x44, 0x01, 0xC9] (t_b23 place_matmul) := by
  have f7 := (spec_4401C9 (place_matmul.pc code 230)).facts
  have r7 := (spec_4401C9 (place_matmul.pc code 230)).run cm blockCode
  refine InstrLast.ofInside (n := 69) (InstrLastInside.out (n := 69) f7 (.reg (.gpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 70) (ρ' := rmap%[(0, 0), (1, 69), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 67), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 231)) f7 r7 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 71) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b24_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 231) (pxorXmmXmmEffect (π.pc code 231) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (pxorXmmXmmEffect (π.pc code 231) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b24_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 24)) (place_matmul.pc code 231)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b24_0 place_matmul)
      rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 232) := by
  have f0 := (spec_660FEFC0 (place_matmul.pc code 231)).facts
  have r0 := (spec_660FEFC0 (place_matmul.pc code 231)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 232) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b24 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.out (π.pc code 232) (cvtsi2ssXmmR32Effect (π.pc code 232) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .gpr 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 1, 39]
    (.letOp (n := 58) (.out (π.pc code 232) (cvtsi2ssXmmR32Effect (π.pc code 232) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .gpr 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 1, 39]
    (.letOp (n := 59) (.exec (π.pc code 232) (FpMasked (fun s => s.RIP = (π.pc code 232))) (cvtsi2ssXmmR32Effect (π.pc code 232) 4 0 1) (Reg.operands [.xmm 0, .gpr 1, .mxcsr] [])) #v[55, 1, 39]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))

theorem last_b24 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place_matmul ctx (ir place_matmul)) rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 232)
      [0xF3, 0x0F, 0x2A, 0xC1] (t_b24 place_matmul) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 232) (FpMasked (fun s => s.RIP = (place_matmul.pc code 232))) (cvtsi2ssXmmR32Effect (place_matmul.pc code 232) 4 0 1)
      [.xmm 0, .gpr 1, .mxcsr] [] [.mxcsr, .xmm 0, .rip] :=
    ((cvtsi2ssXmmR32Effect_footprint (place_matmul.pc code 232) 4 0 1).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x0F, 0x2A, 0xC1]) f1
    (fun tsc pf => (StepEffectAt.of_fp fpSsePre (cvtsi2ss_xmm_r32_effect_step (place_matmul.pc code 232) 0xc1 (by kernel_decide)) cvtsi2ssXmmR32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSsePre (cvtsi2ss_xmm_r32_effect_exact (place_matmul.pc code 232) 0xc1 (by kernel_decide)) cvtsi2ssXmmR32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 57) (InstrLastInside.out (n := 57) f1 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrLastInside.out (n := 58) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrLastInside.exec (n := 59) (ρ' := rmap%[(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place_matmul.pc code 233)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 60) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b25_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 233) (cdqEffect (π.pc code 233) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (cdqEffect (π.pc code 233) 1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b25_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 25)) (place_matmul.pc code 233)
      [0x99] (o_b25_0 place_matmul)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 234) := by
  have f0 := (spec_99 (place_matmul.pc code 233)).facts
  have r0 := (spec_99 (place_matmul.pc code 233)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 234) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 234) (addR64R64Effect (π.pc code 234) 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 12] []) (.reg (.gpr 3))) #v[3, 12]
    (.letOp (n := 58) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (addR64R64Effect (π.pc code 234) 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.nil))

theorem instr_b25_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 234)
      [0x4C, 0x01, 0xE3] (o_b25_1 place_matmul)
      rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 235) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 234) (fun s => s.RIP = (place_matmul.pc code 234)) (addR64R64Effect (place_matmul.pc code 234) 3 12)
      [.gpr 3, .gpr 12] [] [.reg 3, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_matmul.pc code 234) 3 12).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xE3]) f1
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_matmul.pc code 234) 0x4c 0xe3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_matmul.pc code 234) 0x4c 0xe3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 235) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 235) (addR64R64Effect (π.pc code 235) 5 12) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 12] []) (.reg (.gpr 5))) #v[5, 12]
    (.letOp (n := 60) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (addR64R64Effect (π.pc code 235) 5 12) (Reg.operands [.gpr 5, .gpr 12] [])) #v[5, 12]
    (.nil))

theorem instr_b25_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 235)
      [0x4C, 0x01, 0xE5] (o_b25_2 place_matmul)
      rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 236) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 235) (fun s => s.RIP = (place_matmul.pc code 235)) (addR64R64Effect (place_matmul.pc code 235) 5 12)
      [.gpr 5, .gpr 12] [] [.reg 5, .flags, .rip] :=
    ((addR64R64Effect_footprint (place_matmul.pc code 235) 5 12).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x01, 0xE5]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step (place_matmul.pc code 235) 0x4c 0xe5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact (place_matmul.pc code 235) 0x4c 0xe5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 236) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 236) (idivR32Effect (π.pc code 236) 2 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[6, 55, 0]
    (.letOp (n := 62) (.exec (π.pc code 236) (DivPre (fun s => s.RIP = (π.pc code 236)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 6 : Operand 32).read s))) (idivR32Effect (π.pc code 236) 2 6) (Reg.operands [.gpr 6, .gpr 2, .gpr 0] [])) #v[6, 55, 0]
    (.nil))

theorem instr_b25_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 236)
      [0xF7, 0xFE] (o_b25_3 place_matmul)
      rmap%[(0, 61), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 237) := by
  have f3 := (spec_F7FE (place_matmul.pc code 236)).facts
  have r3 := (spec_F7FE (place_matmul.pc code 236)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 237) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 237) (cdqeEffect (π.pc code 237) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (cdqeEffect (π.pc code 237) 2) (Reg.operands [.gpr 0] [])) #v[61]
    (.nil))

theorem instr_b25_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 237)
      [0x48, 0x98] (o_b25_4 place_matmul)
      rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 238) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 237) (fun s => s.RIP = (place_matmul.pc code 237)) (cdqeEffect (place_matmul.pc code 237) 2)
      [.gpr 0] [] [.reg 0, .rip] :=
    ((cdqeEffect_footprint (place_matmul.pc code 237) 2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) f4
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step (place_matmul.pc code 237) 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact (place_matmul.pc code 237) 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 238) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 68 :=
  .letOp (n := 65) (.out (π.pc code 238) (mulssXmmM32Effect (π.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 13, .gpr 0] []) (.reg (.mxcsr))) #v[23, 39, 13, 63]
    (.letOp (n := 66) (.out (π.pc code 238) (mulssXmmM32Effect (π.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 13, .gpr 0] []) (.reg (.xmm 0))) #v[23, 39, 13, 63]
    (.letOp (n := 67) (.exec (π.pc code 238) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 238) (fun s => AddrMode.addr (.sib 13 (some 0) 2 (.d8 0x0)) s ((π.pc code 238) + BitVec.ofNat 64 7)) 4))) (mulssXmmM32Effect (π.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))) (Reg.operands [.xmm 0, .mxcsr, .gpr 13, .gpr 0] [])) #v[23, 39, 13, 63]
    (.nil)))

theorem instr_b25_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 238)
      [0xF3, 0x41, 0x0F, 0x59, 0x44, 0x85, 0x00] (o_b25_5 place_matmul)
      rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 239) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 238) (FpMasked (ForAllInputs (DataLoadPre (place_matmul.pc code 238) (fun s => AddrMode.addr (.sib 13 (some 0) 2 (.d8 0x0)) s ((place_matmul.pc code 238) + BitVec.ofNat 64 7)) 4))) (mulssXmmM32Effect (place_matmul.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0)))
      [.xmm 0, .mxcsr, .gpr 13, .gpr 0] [] [.mxcsr, .xmm 0, .rip] :=
    ((mulssXmmM32Effect_footprint (place_matmul.pc code 238) 7 0 (.sib 13 (some 0) 2 (.d8 0x0))).facts (FpMasked.of_stateOf (by decide) (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl))))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF3, 0x41, 0x0F, 0x59, 0x44, 0x85, 0x00]) f5
    (fun tsc pf => (StepEffectAt.of_fp fpSseLoadPre (mulss_xmm_m32_rex_effect_step_data (place_matmul.pc code 238) 0x41 (by kernel_decide) 0 (.sib 13 (some 0) 2 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSseLoadPre (mulss_xmm_m32_rex_effect_exact_data (place_matmul.pc code 238) 0x41 (by kernel_decide) 0 (.sib 13 (some 0) 2 (.d8 0x0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) mulssXmmM32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f5 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 66) f5 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 67) (ρ' := rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 239) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b25_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 68 70 :=
  .letOp (n := 68) (.out (π.pc code 239) (movR32R32Effect (π.pc code 239) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 69) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR32R32Effect (π.pc code 239) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b25_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 68) engineMachine cm blockCode rmap%[(0, 63), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 239)
      [0x89, 0xF8] (o_b25_6 place_matmul)
      rmap%[(0, 68), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place_matmul.pc code 240) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_matmul.pc code 239) (fun s => s.RIP = (place_matmul.pc code 239)) (movR32R32Effect (place_matmul.pc code 239) 2 0 7)
      [.gpr 7] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place_matmul.pc code 239) 2 0 7).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xF8]) f6
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place_matmul.pc code 239) 0xf8 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place_matmul.pc code 239) 0xf8 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 68) (InstrInsideOn.out (n := 68) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 69) (ρ' := rmap%[(0, 68), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 66), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place_matmul.pc code 240) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.matmul
