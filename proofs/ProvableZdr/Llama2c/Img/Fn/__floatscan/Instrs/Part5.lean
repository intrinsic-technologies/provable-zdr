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

private theorem spec_4585D2 (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xD2] (fun s => s.RIP = p) (testR32R32Effect p 3 10 10)
      [.gpr 10, .gpr 10] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xD2]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xd2 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 10 10).facts pre_rip)

private theorem spec_4883F907 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xF9, 0x07] (fun s => s.RIP = p) (cmpR64Imm8Effect p 1 0x7)
      [.gpr 1] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF9, 0x07]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step p 0x48 0xf9 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact p 0x48 0xf9 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64Imm8Effect_footprint p 1 0x7).facts pre_rip)

private theorem spec_41C1E704 (p : BitVec 64) :
    EngineSpec p [0x41, 0xC1, 0xE7, 0x04] (fun s => s.RIP = p) (shlR32Effect p 4 15 4)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE7, 0x04]) ?f
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step p 0x41 0xe7 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact p 0x41 0xe7 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((shlR32Effect_footprint p 4 15 4).facts pre_rip)

private theorem spec_488D4101 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8D, 0x41, 0x01] (fun s => s.RIP = p) (leaR64Effect p 0 (.base 1 (.d8 0x1)))
      [.gpr 1] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x41, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step p 0x48 (by kernel_decide) 0 (.base 1 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact p 0x48 (by kernel_decide) 0 (.base 1 (.d8 0x1)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((leaR64Effect_footprint p 0 (.base 1 (.d8 0x1))).facts pre_rip)

private theorem spec_807C245B00 (p : BitVec 64) :
    EngineSpec p [0x80, 0x7C, 0x24, 0x5B, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s (p + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect p 5 (.sib 4 none 0 (.d8 0x5b)) 0x0)
      [.gpr 4] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x80, 0x7C, 0x24, 0x5B, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data p (.sib 4 none 0 (.d8 0x5b)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data p (.sib 4 none 0 (.d8 0x5b)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpM8Imm8Effect_footprint p 5 (.sib 4 none 0 (.d8 0x5b)) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_488B4308 (p : BitVec 64) :
    EngineSpec p [0x48, 0x8B, 0x43, 0x08] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 4)) 8)) (movR64M64Effect p 0 (.base 3 (.d8 0x8)))
      [.gpr 3] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x43, 0x08]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data p 0x48 (by kernel_decide) 0 (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64M64Effect_footprint p 0 (.base 3 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_4883E802 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xE8, 0x02] (fun s => s.RIP = p) (subR64Imm8Effect p 0 0x2)
      [.gpr 0] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xE8, 0x02]) ?f
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step p 0x48 0xe8 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact p 0x48 0xe8 0x2 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subR64Imm8Effect_footprint p 0 0x2).facts pre_rip)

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

private theorem spec_31F6 (p : BitVec 64) :
    EngineSpec p [0x31, 0xF6] (fun s => s.RIP = p) (xorR32R32Effect p 2 6 6)
      [] [] [.reg 6, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xF6]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 6).facts pre_rip)

private theorem spec_4889DF (p : BitVec 64) :
    EngineSpec p [0x48, 0x89, 0xDF] (fun s => s.RIP = p) (movR64R64Effect p 7 3)
      [.gpr 3] [] [.reg 7, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xDF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact p 0x48 0xdf (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movR64R64Effect_footprint p 7 3).facts pre_rip)

private theorem spec_660FEFC0 (p : BitVec 64) :
    EngineSpec p [0x66, 0x0F, 0xEF, 0xC0] (fun s => s.RIP = p) (pxorXmmXmmEffect p 4 0 0)
      [.xmm 0, .xmm 0] [] [.xmm 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((pxorXmmXmmEffect_footprint p 4 0 0).facts pre_rip)

private theorem spec_44892424 (p : BitVec 64) :
    EngineSpec p [0x44, 0x89, 0x24, 0x24] (ForAllInputs (DataStorePre p (fun s => AddrMode.addr (.sib 4 none 0 .none) s (p + BitVec.ofNat 64 4)) 4)) (movM32R32Effect p 12 (.sib 4 none 0 .none))
      [.gpr 12, .gpr 4] [] [.rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0x24, 0x24]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_effect_step_data p 0x44 (by kernel_decide) 4 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_effect_exact_data p 0x44 (by kernel_decide) 4 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((movM32R32Effect_footprint p 12 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))

private theorem spec_4585FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xFF] (fun s => s.RIP = p) (testR32R32Effect p 3 15 15)
      [.gpr 15, .gpr 15] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 15 15).facts pre_rip)

noncomputable def t_b120 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 110, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 121, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩))

theorem last_b120 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] (place___floatscan.pc code 320)
      [0x74, 0x8B] (t_b120 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x8B])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 320) 4 0x8b))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 320) 4 0x8b))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 110) (fall := place___floatscan.blockAddr code 121) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b121_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 321) (movR32M32LowEffect (π.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 321) (ForAllInputs (DataLoadPre (π.pc code 321) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 321) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b121_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 121)) (place___floatscan.pc code 321)
      [0x8B, 0x74, 0x24, 0x5C] (o_b121_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15)] (place___floatscan.pc code 322) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 321) (ForAllInputs (DataLoadPre (place___floatscan.pc code 321) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((place___floatscan.pc code 321) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place___floatscan.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c)))
      [.gpr 4] [] [.reg 6, .rip] :=
    ((movR32M32LowEffect_footprint (place___floatscan.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x74, 0x24, 0x5C]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place___floatscan.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place___floatscan.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15)]) (p' := place___floatscan.pc code 322) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b121_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 322) (testR32R32Effect (π.pc code 322) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (testR32R32Effect (π.pc code 322) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.nil))

theorem instr_b121_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15)] (place___floatscan.pc code 322)
      [0x85, 0xF6] (o_b121_1 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)] (place___floatscan.pc code 323) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 322) (fun s => s.RIP = (place___floatscan.pc code 322)) (testR32R32Effect (place___floatscan.pc code 322) 2 6 6)
      [.gpr 6, .gpr 6] [] [.flags, .rip] :=
    ((testR32R32Effect_footprint (place___floatscan.pc code 322) 2 6 6).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x85, 0xF6]) f1
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step (place___floatscan.pc code 322) 0xf6 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact (place___floatscan.pc code 322) 0xf6 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)]) (p' := place___floatscan.pc code 323) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b121 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 110, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)] 60⟩ ⟨.local 122, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)] 60⟩))

theorem last_b121 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)] (place___floatscan.pc code 323)
      [0x75, 0x83] (t_b121 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x83])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 323) 5 0x83))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 323) 5 0x83))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 110) (fall := place___floatscan.blockAddr code 122) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b122 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 324)

theorem last_b122 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 122)) (place___floatscan.pc code 324)
      [0xD9, 0x05, 0xB7, 0x59, 0x00, 0x00] (t_b122 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b123 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 325)

theorem last_b123 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 123)) (place___floatscan.pc code 325)
      [0xDB, 0x7C, 0x24, 0x30] (t_b123 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b124_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 326) (ForAllInputs (DataLoadPre (π.pc code 326) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 326) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 326) 10 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b124_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 124)) (place___floatscan.pc code 326)
      [0x44, 0x8B, 0x14, 0x24] (o_b124_0 place___floatscan)
      rmap%[(4, 4)] (place___floatscan.pc code 327) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 326) (ForAllInputs (DataLoadPre (place___floatscan.pc code 326) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___floatscan.pc code 326) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (place___floatscan.pc code 326) 10 (.sib 4 none 0 .none))
      [.gpr 4] [] [.reg 10, .rip] :=
    ((movR32M32Effect_footprint (place___floatscan.pc code 326) 10 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x8B, 0x14, 0x24]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_effect_step_data (place___floatscan.pc code 326) 0x44 (by kernel_decide) 2 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_effect_exact_data (place___floatscan.pc code 326) 0x44 (by kernel_decide) 2 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4)]) (p' := place___floatscan.pc code 327) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b124 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 327)

theorem last_b124 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(4, 4)] (place___floatscan.pc code 327)
      [0xDB, 0x6C, 0x24, 0x20] (t_b124 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b125 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 328)

theorem last_b125 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 125)) (place___floatscan.pc code 328)
      [0xDD, 0xD9] (t_b125 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b126_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 329) (testR32R32Effect (π.pc code 329) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 329) (fun s => s.RIP = (π.pc code 329)) (testR32R32Effect (π.pc code 329) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.nil))

theorem instr_b126_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 126)) (place___floatscan.pc code 329)
      [0x45, 0x85, 0xD2] (o_b126_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 330) := by
  have f0 := (spec_4585D2 (place___floatscan.pc code 329)).facts
  have r0 := (spec_4585D2 (place___floatscan.pc code 329)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 330) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b126_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 330) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 330) 4 9 1)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 9))) #v[9, 1, 55]
    (.letOp (n := 58) (.exec (π.pc code 330) (fun s => s.RIP = (π.pc code 330)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 330) 4 9 1)) (Reg.operands [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[9, 1, 55]
    (.nil))

theorem instr_b126_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 330)
      [0x4C, 0x0F, 0x44, 0xC9] (o_b126_1 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 331) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 330) (fun s => s.RIP = (place___floatscan.pc code 330)) (atFlags (condHolds 4) (cmovR64R64Effect (place___floatscan.pc code 330) 4 9 1))
      [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 9, .rip] :=
    ((cmovR64R64Effect_footprint (place___floatscan.pc code 330) 4 9 1 4).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x0F, 0x44, 0xC9]) f1
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step (place___floatscan.pc code 330) 4 0x4c (by kernel_decide) 0xc9 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact (place___floatscan.pc code 330) 4 0x4c (by kernel_decide) 0xc9 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 9)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 331) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b126_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 63 :=
  .letOp (n := 59) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 61) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))))

theorem instr_b126_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 331)
      [0x48, 0x83, 0xF9, 0x07] (o_b126_2 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)] (place___floatscan.pc code 332) := by
  have f2 := (spec_4883F907 (place___floatscan.pc code 331)).facts
  have r2 := (spec_4883F907 (place___floatscan.pc code 331)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 61) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)]) (p' := place___floatscan.pc code 332) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b126 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 187, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)] 64⟩ ⟨.local 127, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)] 64⟩))

theorem last_b126 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)] (place___floatscan.pc code 332)
      [0x0F, 0x8F, 0xDD, 0x02, 0x00, 0x00] (t_b126 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xDD, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 332) 15 0x2dd))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 332) 15 0x2dd))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 187) (fall := place___floatscan.blockAddr code 127) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b127_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 333) (shlR32Effect (π.pc code 333) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (shlR32Effect (π.pc code 333) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b127_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 127)) (place___floatscan.pc code 333)
      [0x41, 0xC1, 0xE7, 0x04] (o_b127_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 334) := by
  have f0 := (spec_41C1E704 (place___floatscan.pc code 333)).facts
  have r0 := (spec_41C1E704 (place___floatscan.pc code 333)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 334) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b127_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 334) (leaR64Effect (π.pc code 334) 0 (.base 1 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (leaR64Effect (π.pc code 334) 0 (.base 1 (.d8 0x1))) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b127_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 334)
      [0x48, 0x8D, 0x41, 0x01] (o_b127_1 place___floatscan)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 335) := by
  have f1 := (spec_488D4101 (place___floatscan.pc code 334)).facts
  have r1 := (spec_488D4101 (place___floatscan.pc code 334)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 335) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b127_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 335) (cmpR64Imm8Effect (π.pc code 335) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (cmpR64Imm8Effect (π.pc code 335) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b127_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 335)
      [0x48, 0x83, 0xF9, 0x07] (o_b127_2 place___floatscan)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)] (place___floatscan.pc code 336) := by
  have f2 := (spec_4883F907 (place___floatscan.pc code 335)).facts
  have r2 := (spec_4883F907 (place___floatscan.pc code 335)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)]) (p' := place___floatscan.pc code 336) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b127 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 181, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)] 62⟩ ⟨.local 128, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)] 62⟩))

theorem last_b127 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)] (place___floatscan.pc code 336)
      [0x0F, 0x85, 0x81, 0x02, 0x00, 0x00] (t_b127 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x81, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 336) 5 0x281))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 336) 5 0x281))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 61) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 181) (fall := place___floatscan.blockAddr code 128) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b128 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 187, RegMap.args (entryMap (live 128)) 55⟩)

theorem last_b128 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 128)) (place___floatscan.pc code 337)
      [0xE9, 0xC6, 0x02, 0x00, 0x00] (t_b128 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xC6, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 337) 0x2c6 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 337) 0x2c6 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 187) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b129 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 338)

theorem last_b129 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 129)) (place___floatscan.pc code 338)
      [0xDD, 0xD8] (t_b129 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b130_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 339) (cmpM8Imm8Effect (π.pc code 339) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 339) (ForAllInputs (DataLoadPre (π.pc code 339) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 339) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 339) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b130_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 130)) (place___floatscan.pc code 339)
      [0x80, 0x7C, 0x24, 0x5B, 0x00] (o_b130_0 place___floatscan)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 340) := by
  have f0 := (spec_807C245B00 (place___floatscan.pc code 339)).facts
  have r0 := (spec_807C245B00 (place___floatscan.pc code 339)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 340) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b130_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 340) (movR64M64Effect (π.pc code 340) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 340) (ForAllInputs (DataLoadPre (π.pc code 340) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 340) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 340) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b130_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 340)
      [0x48, 0x8B, 0x43, 0x08] (o_b130_1 place___floatscan)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 341) := by
  have f1 := (spec_488B4308 (place___floatscan.pc code 340)).facts
  have r1 := (spec_488B4308 (place___floatscan.pc code 340)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 341) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b130 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 135, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 131, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b130 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 341)
      [0x74, 0x1C] (t_b130 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x1C])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 341) 4 0x1c))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 341) 4 0x1c))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 135) (fall := place___floatscan.blockAddr code 131) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b131_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 342) (testR32R32Effect (π.pc code 342) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 342) (fun s => s.RIP = (π.pc code 342)) (testR32R32Effect (π.pc code 342) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.nil))

theorem instr_b131_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 131)) (place___floatscan.pc code 342)
      [0x45, 0x85, 0xD2] (o_b131_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 343) := by
  have f0 := (spec_4585D2 (place___floatscan.pc code 342)).facts
  have r0 := (spec_4585D2 (place___floatscan.pc code 342)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 343) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b131 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 197, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 132, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b131 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 343)
      [0x0F, 0x85, 0x13, 0x03, 0x00, 0x00] (t_b131 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x13, 0x03, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 343) 5 0x313))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 343) 5 0x313))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 197) (fall := place___floatscan.blockAddr code 132) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b132_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 344) (subR64Imm8Effect (π.pc code 344) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 344) (fun s => s.RIP = (π.pc code 344)) (subR64Imm8Effect (π.pc code 344) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b132_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 132)) (place___floatscan.pc code 344)
      [0x48, 0x83, 0xE8, 0x02] (o_b132_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 345) := by
  have f0 := (spec_4883E802 (place___floatscan.pc code 344)).facts
  have r0 := (spec_4883E802 (place___floatscan.pc code 344)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 345) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b132_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 345) (ForAllInputs (DataStorePre (π.pc code 345) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 345) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 345) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b132_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 345)
      [0x48, 0x89, 0x43, 0x08] (o_b132_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 346) := by
  have f1 := (spec_48894308 (place___floatscan.pc code 345)).facts
  have r1 := (spec_48894308 (place___floatscan.pc code 345)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 346) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b132 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 139, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b132 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 346)
      [0xEB, 0x1F] (t_b132 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x1F])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 346) 0x1f (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 346) 0x1f (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 139) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b133_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 347) (cmpM8Imm8Effect (π.pc code 347) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 347) (ForAllInputs (DataLoadPre (π.pc code 347) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 347) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 347) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b133_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 133)) (place___floatscan.pc code 347)
      [0x80, 0x7C, 0x24, 0x5B, 0x00] (o_b133_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 348) := by
  have f0 := (spec_807C245B00 (place___floatscan.pc code 347)).facts
  have r0 := (spec_807C245B00 (place___floatscan.pc code 347)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 348) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b133 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 139, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 134, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b133 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 348)
      [0x75, 0x18] (t_b133 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x18])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 348) 5 0x18))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 348) 5 0x18))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 139) (fall := place___floatscan.blockAddr code 134) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b134 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 136, RegMap.args (entryMap (live 134)) 55⟩)

theorem last_b134 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 134)) (place___floatscan.pc code 349)
      [0xEB, 0x08] (t_b134 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x08])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 349) 0x8 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 349) 0x8 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 136) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b135_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 350) (subR64Imm8Effect (π.pc code 350) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 350) (fun s => s.RIP = (π.pc code 350)) (subR64Imm8Effect (π.pc code 350) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b135_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 135)) (place___floatscan.pc code 350)
      [0x48, 0x83, 0xE8, 0x01] (o_b135_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 351) := by
  have f0 := (spec_4883E801 (place___floatscan.pc code 350)).facts
  have r0 := (spec_4883E801 (place___floatscan.pc code 350)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 351) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b135 (π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.exec (π.pc code 351) (ForAllInputs (DataStorePre (π.pc code 351) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 351) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 351) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 136, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))

theorem last_b135 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 351)
      [0x48, 0x89, 0x43, 0x08] (t_b135 place___floatscan) := by
  have f1 := (spec_48894308 (place___floatscan.pc code 351)).facts
  have r1 := (spec_48894308 (place___floatscan.pc code 351)).run cm blockCode
  exact InstrLast.ofInside (n := 57) (InstrLastInside.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := (place___floatscan.pc code 352)) f1 r1 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 58) (by kernel_rfl) (by kernel_decide)))

noncomputable def o_b136_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 352) (xorR32R32Effect (π.pc code 352) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 352) (fun s => s.RIP = (π.pc code 352)) (xorR32R32Effect (π.pc code 352) 2 6 6) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b136_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 136)) (place___floatscan.pc code 352)
      [0x31, 0xF6] (o_b136_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 353) := by
  have f0 := (spec_31F6 (place___floatscan.pc code 352)).facts
  have r0 := (spec_31F6 (place___floatscan.pc code 352)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 353) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b136_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 353) (movR64R64Effect (π.pc code 353) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (movR64R64Effect (π.pc code 353) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b136_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 353)
      [0x48, 0x89, 0xDF] (o_b136_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 354) := by
  have f1 := (spec_4889DF (place___floatscan.pc code 353)).facts
  have r1 := (spec_4889DF (place___floatscan.pc code 353)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 354) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b136 (π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.out (π.pc code 354) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 355)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 354) (ForAllInputs (DataPushPre (π.pc code 354))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 355)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 355⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 137, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))

theorem last_b136 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 354)
      [0xE8, 0xA5, 0x04, 0x00, 0x00] (t_b136 place___floatscan) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 354) (ForAllInputs (DataPushPre (place___floatscan.pc code 354))) (callEffect (fun _ => (place___floatscan.sym "__shlim")) (place___floatscan.pc code 355))
      [.gpr 4] [] [.reg 4, .rip] :=
    ((callEffect_footprint (place___floatscan.pc code 354) (place___floatscan.sym "__shlim") (place___floatscan.pc code 355)).facts (ForAllInputs.of_stateOf (DataStorePre.of_stateOf (by lift_reads))))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xE8, 0xA5, 0x04, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data (place___floatscan.pc code 354) 0x4a5 (by rw [hl]; decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun hl => (call_rel32_effect_exact_data (place___floatscan.pc code 354) 0x4a5 (by rw [hl]; decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 59) (InstrLastInside.out (n := 59) f2 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 60) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.sym "__shlim") f2 r2 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.callFn (n := 61) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide))

noncomputable def t_b137 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .terminate (.br ⟨.local 139, RegMap.args (entryMap (live 137)) 55⟩)

theorem last_b137 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 137)) (place___floatscan.pc code 355)
      [0xEB, 0x02] (t_b137 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x02])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 355) 0x2 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 355) 0x2 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 55) r0 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 139) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b138 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 356)

theorem last_b138 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 138)) (place___floatscan.pc code 356)
      [0xDD, 0xD8] (t_b138 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b139_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 357) (pxorXmmXmmEffect (π.pc code 357) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (pxorXmmXmmEffect (π.pc code 357) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.nil))

theorem instr_b139_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 139)) (place___floatscan.pc code 357)
      [0x66, 0x0F, 0xEF, 0xC9] (o_b139_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 358) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 357) (fun s => s.RIP = (place___floatscan.pc code 357)) (pxorXmmXmmEffect (place___floatscan.pc code 357) 4 1 1)
      [.xmm 1, .xmm 1] [] [.xmm 1, .rip] :=
    ((pxorXmmXmmEffect_footprint (place___floatscan.pc code 357) 4 1 1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x0F, 0xEF, 0xC9]) f0
    (fun tsc pf => (StepEffectAt.of_sse2 (pxor_xmm_xmm_effect_step (place___floatscan.pc code 357) 0xc9 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2 (pxor_xmm_xmm_effect_exact (place___floatscan.pc code 357) 0xc9 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 358) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b139_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 358) (pxorXmmXmmEffect (π.pc code 358) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 358) (fun s => s.RIP = (π.pc code 358)) (pxorXmmXmmEffect (π.pc code 358) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.nil))

theorem instr_b139_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 358)
      [0x66, 0x0F, 0xEF, 0xC0] (o_b139_1 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 359) := by
  have f1 := (spec_660FEFC0 (place___floatscan.pc code 358)).facts
  have r1 := (spec_660FEFC0 (place___floatscan.pc code 358)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.xmm 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 359) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b139_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 359) (cvtsi2sdXmmR32Effect (π.pc code 359) 5 1 12) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 12, .mxcsr] []) (.reg (.mxcsr))) #v[55, 12, 39]
    (.letOp (n := 60) (.out (π.pc code 359) (cvtsi2sdXmmR32Effect (π.pc code 359) 5 1 12) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 12, .mxcsr] []) (.reg (.xmm 1))) #v[55, 12, 39]
    (.letOp (n := 61) (.exec (π.pc code 359) (FpMasked (fun s => s.RIP = (π.pc code 359))) (cvtsi2sdXmmR32Effect (π.pc code 359) 5 1 12) (Reg.operands [.xmm 1, .gpr 12, .mxcsr] [])) #v[55, 12, 39]
    (.nil)))

theorem instr_b139_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 359)
      [0xF2, 0x41, 0x0F, 0x2A, 0xCC] (o_b139_2 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 360) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 359) (FpMasked (fun s => s.RIP = (place___floatscan.pc code 359))) (cvtsi2sdXmmR32Effect (place___floatscan.pc code 359) 5 1 12)
      [.xmm 1, .gpr 12, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((cvtsi2sdXmmR32Effect_footprint (place___floatscan.pc code 359) 5 1 12).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x41, 0x0F, 0x2A, 0xCC]) f2
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (cvtsi2sd_xmm_r32_rex_effect_step (place___floatscan.pc code 359) 0x41 (by kernel_decide) 0xcc (by kernel_decide)) cvtsi2sdXmmR32Ok_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (cvtsi2sd_xmm_r32_rex_effect_exact (place___floatscan.pc code 359) 0x41 (by kernel_decide) 0xcc (by kernel_decide)) cvtsi2sdXmmR32Ok_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 360) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b139_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 62 65 :=
  .letOp (n := 62) (.out (π.pc code 360) (mulsdXmmXmmEffect (π.pc code 360) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 360) (mulsdXmmXmmEffect (π.pc code 360) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 360) (FpMasked (fun s => s.RIP = (π.pc code 360))) (mulsdXmmXmmEffect (π.pc code 360) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 57, 59]
    (.nil)))

theorem instr_b139_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 62) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 360)
      [0xF2, 0x0F, 0x59, 0xC8] (o_b139_3 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 361) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 360) (FpMasked (fun s => s.RIP = (place___floatscan.pc code 360))) (mulsdXmmXmmEffect (place___floatscan.pc code 360) 4 1 0)
      [.xmm 1, .xmm 0, .mxcsr] [] [.mxcsr, .xmm 1, .rip] :=
    ((mulsdXmmXmmEffect_footprint (place___floatscan.pc code 360) 4 1 0).facts (FpMasked.of_stateOf (by decide) pre_rip))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x59, 0xC8]) f3
    (fun tsc pf => (StepEffectAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_step (place___floatscan.pc code 360) 0xc8 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (fun tsc pf => (StepExactAt.of_fp fpSse2Pre (mulsd_xmm_xmm_effect_exact (place___floatscan.pc code 360) 0xc8 (by kernel_decide)) mulsdXmmXmmOk_total tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 62) (InstrInsideOn.out (n := 62) f3 (.reg (.mxcsr)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 63) f3 (.reg (.xmm 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 361) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b139_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 66 :=
  .letOp (n := 65) (.exec (π.pc code 361) (ForAllInputs (DataStorePre (π.pc code 361) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 361) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 361) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.xmm 1, .gpr 4] [])) #v[63, 4]
    (.nil)

theorem instr_b139_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 361)
      [0xF2, 0x0F, 0x11, 0x0C, 0x24] (o_b139_4 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 362) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 361) (ForAllInputs (DataStorePre (place___floatscan.pc code 361) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___floatscan.pc code 361) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (place___floatscan.pc code 361) 5 1 (.sib 4 none 0 .none))
      [.xmm 1, .gpr 4] [] [.rip] :=
    ((movsdM64XmmEffect_footprint (place___floatscan.pc code 361) 5 1 (.sib 4 none 0 .none)).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF2, 0x0F, 0x11, 0x0C, 0x24]) f4
    (fun tsc pf => (StepEffectAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_step_data (place___floatscan.pc code 361) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_sse2Store (fun _ => (movsd_m64_xmm_effect_exact_data (place___floatscan.pc code 361) 1 (.sib 4 none 0 .none) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 65) (InstrInsideOn.exec (n := 65) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 362) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b139_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 66 77 :=
  .letOp (n := 66) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 0)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 0))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 67) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 1)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 1))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 68) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 2)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 2))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 69) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 3)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 3))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 70) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 4)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 4))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 71) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 5)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 5))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 72) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 6)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 6))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 73) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 7)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 7))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 74) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 75) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 76) (.exec (π.pc code 362) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 362) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 362) + BitVec.ofNat 64 3)) 8))) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.nil)))))))))))

theorem instr_b139_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 66) engineMachine cm blockCode rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 362)
      [0xDD, 0x04, 0x24] (o_b139_5 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 363) := by
  have x5 : EngineSpec (place___floatscan.pc code 362) [0xDD, 0x04, 0x24] (X87Guard false (ForAllInputs (DataLoadPre (place___floatscan.pc code 362) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((place___floatscan.pc code 362) + BitVec.ofNat 64 3)) 8))) (fld64Effect (place___floatscan.pc code 362) 3 (.sib 4 none 0 .none))
      [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [] [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .ftw, .fsw, .fcc, .fpuPtr, .rip] :=
    (fld64EngineSpec (place___floatscan.pc code 362) [] (.sib 4 none 0 .none) (by decide) (X87Prefixes.legacy (.sib 4 none 0 .none) rfl rfl) rfl (by decide) (by decide) (by decide))
  refine InstrStepOn.ofInside (n := 66) (InstrInsideOn.out (n := 66) x5.facts (.reg (.fpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 67) x5.facts (.reg (.fpr 1)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 68) x5.facts (.reg (.fpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 69) x5.facts (.reg (.fpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 70) x5.facts (.reg (.fpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 71) x5.facts (.reg (.fpr 5)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 72) x5.facts (.reg (.fpr 6)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 73) x5.facts (.reg (.fpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 74) x5.facts (.reg (.ftw)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 75) x5.facts (.reg (.fsw)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 76) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 363) x5.facts (x5.run cm blockCode) (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b139 (_π : Placement) : Body LinuxUser.KernelData 77 :=
  .terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)] 77⟩)

theorem last_b139 (cm blockCode : CodeMap) :
    InstrLast (n := 77) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 363)
      [0xE9, 0xCB, 0xFB, 0xFF, 0xFF] (t_b139 place___floatscan) := by
  have r6 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xCB, 0xFB, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 363) 0xfffffbcb (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 363) 0xfffffbcb (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 77) r6 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 31) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b140_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 364) (shlR32Effect (π.pc code 364) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (shlR32Effect (π.pc code 364) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b140_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 140)) (place___floatscan.pc code 364)
      [0x41, 0xC1, 0xE7, 0x04] (o_b140_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 365) := by
  have f0 := (spec_41C1E704 (place___floatscan.pc code 364)).facts
  have r0 := (spec_41C1E704 (place___floatscan.pc code 364)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 365) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b140 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)

theorem last_b140 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 365)
      [0xE9, 0x56, 0x02, 0x00, 0x00] (t_b140 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x56, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 365) 0x256 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 365) 0x256 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 187) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b141_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 366) (shlR32Effect (π.pc code 366) 4 15 8) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 366) (fun s => s.RIP = (π.pc code 366)) (shlR32Effect (π.pc code 366) 4 15 8) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b141_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 141)) (place___floatscan.pc code 366)
      [0x41, 0xC1, 0xE7, 0x08] (o_b141_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 367) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 366) (fun s => s.RIP = (place___floatscan.pc code 366)) (shlR32Effect (place___floatscan.pc code 366) 4 15 8)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    ((shlR32Effect_footprint (place___floatscan.pc code 366) 4 15 8).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE7, 0x08]) f0
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step (place___floatscan.pc code 366) 0x41 0xe7 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact (place___floatscan.pc code 366) 0x41 0xe7 0x8 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 367) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b141 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)

theorem last_b141 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 367)
      [0xE9, 0x4D, 0x02, 0x00, 0x00] (t_b141 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x4D, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 367) 0x24d (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 367) 0x24d (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 187) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b142_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 368) (shlR32Effect (π.pc code 368) 4 15 12) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 368) (fun s => s.RIP = (π.pc code 368)) (shlR32Effect (π.pc code 368) 4 15 12) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b142_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 142)) (place___floatscan.pc code 368)
      [0x41, 0xC1, 0xE7, 0x0C] (o_b142_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 369) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 368) (fun s => s.RIP = (place___floatscan.pc code 368)) (shlR32Effect (place___floatscan.pc code 368) 4 15 12)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    ((shlR32Effect_footprint (place___floatscan.pc code 368) 4 15 12).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE7, 0x0C]) f0
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step (place___floatscan.pc code 368) 0x41 0xe7 0xc (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact (place___floatscan.pc code 368) 0x41 0xe7 0xc (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 369) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b142 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)

theorem last_b142 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 369)
      [0xE9, 0x44, 0x02, 0x00, 0x00] (t_b142 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x44, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 369) 0x244 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 369) 0x244 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 187) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b143_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 370) (shlR32Effect (π.pc code 370) 4 15 16) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (shlR32Effect (π.pc code 370) 4 15 16) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b143_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 143)) (place___floatscan.pc code 370)
      [0x41, 0xC1, 0xE7, 0x10] (o_b143_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 371) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 370) (fun s => s.RIP = (place___floatscan.pc code 370)) (shlR32Effect (place___floatscan.pc code 370) 4 15 16)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    ((shlR32Effect_footprint (place___floatscan.pc code 370) 4 15 16).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE7, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step (place___floatscan.pc code 370) 0x41 0xe7 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact (place___floatscan.pc code 370) 0x41 0xe7 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 371) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b143 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)

theorem last_b143 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 371)
      [0xE9, 0x3B, 0x02, 0x00, 0x00] (t_b143 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x3B, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 371) 0x23b (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 371) 0x23b (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 187) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b144_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 372) (shlR32Effect (π.pc code 372) 4 15 20) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (shlR32Effect (π.pc code 372) 4 15 20) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b144_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 144)) (place___floatscan.pc code 372)
      [0x41, 0xC1, 0xE7, 0x14] (o_b144_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 373) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 372) (fun s => s.RIP = (place___floatscan.pc code 372)) (shlR32Effect (place___floatscan.pc code 372) 4 15 20)
      [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 15, .flags, .rip] :=
    ((shlR32Effect_footprint (place___floatscan.pc code 372) 4 15 20).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE7, 0x14]) f0
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step (place___floatscan.pc code 372) 0x41 0xe7 0x14 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact (place___floatscan.pc code 372) 0x41 0xe7 0x14 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 373) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b144 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)

theorem last_b144 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 373)
      [0xE9, 0x32, 0x02, 0x00, 0x00] (t_b144 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x32, 0x02, 0x00, 0x00])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 373) 0x232 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 373) 0x232 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 57) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 187) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b145_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (movR32R32Effect (π.pc code 374) 2 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.nil)

theorem instr_b145_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 145)) (place___floatscan.pc code 374)
      [0x89, 0xEE] (o_b145_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (9, 9)] (place___floatscan.pc code 375) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 374) (fun s => s.RIP = (place___floatscan.pc code 374)) (movR32R32Effect (place___floatscan.pc code 374) 2 6 5)
      [.gpr 5] [] [.reg 6, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 374) 2 6 5).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xEE]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___floatscan.pc code 374) 0xee (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___floatscan.pc code 374) 0xee (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (9, 9)]) (p' := place___floatscan.pc code 375) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b145_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (movR64R64Effect (π.pc code 375) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b145_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (9, 9)] (place___floatscan.pc code 375)
      [0x48, 0x89, 0xDF] (o_b145_1 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (9, 9)] (place___floatscan.pc code 376) := by
  have f1 := (spec_4889DF (place___floatscan.pc code 375)).facts
  have r1 := (spec_4889DF (place___floatscan.pc code 375)).run cm blockCode
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (9, 9)]) (p' := place___floatscan.pc code 376) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b145_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 376) (ForAllInputs (DataStorePre (π.pc code 376) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 376) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 376) 9 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.nil)

theorem instr_b145_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (4, 4), (5, 5), (9, 9)] (place___floatscan.pc code 376)
      [0x4C, 0x89, 0x4C, 0x24, 0x10] (o_b145_2 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (9, 9)] (place___floatscan.pc code 377) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 376) (ForAllInputs (DataStorePre (place___floatscan.pc code 376) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place___floatscan.pc code 376) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place___floatscan.pc code 376) 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 9, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place___floatscan.pc code 376) 9 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x89, 0x4C, 0x24, 0x10]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place___floatscan.pc code 376) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place___floatscan.pc code 376) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (9, 9)]) (p' := place___floatscan.pc code 377) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b145 (π : Placement) : Body LinuxUser.KernelData 58 :=
  cutBlock (π.pc code 377)

theorem last_b145 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (9, 9)] (place___floatscan.pc code 377)
      [0xDB, 0x3C, 0x24] (t_b145 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b146_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 378) (fun s => s.RIP = (π.pc code 378)) (movR32Imm32Effect (π.pc code 378) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b146_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 146)) (place___floatscan.pc code 378)
      [0xBA, 0x01, 0x00, 0x00, 0x00] (o_b146_0 place___floatscan)
      rmap%[(4, 4)] (place___floatscan.pc code 379) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 378) (fun s => s.RIP = (place___floatscan.pc code 378)) (movR32Imm32Effect (place___floatscan.pc code 378) 5 2 0x1)
      [] [] [.reg 2, .rip] :=
    ((movR32Imm32Effect_footprint (place___floatscan.pc code 378) 5 2 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBA, 0x01, 0x00, 0x00, 0x00]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___floatscan.pc code 378) 0xba (by kernel_decide) 0x1) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___floatscan.pc code 378) 0xba (by kernel_decide) 0x1) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4)]) (p' := place___floatscan.pc code 379) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b146_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 379) (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 379) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 379) 9 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b146_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(4, 4)] (place___floatscan.pc code 379)
      [0x4C, 0x8B, 0x4C, 0x24, 0x10] (o_b146_1 place___floatscan)
      rmap%[(4, 4)] (place___floatscan.pc code 380) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 379) (ForAllInputs (DataLoadPre (place___floatscan.pc code 379) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place___floatscan.pc code 379) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place___floatscan.pc code 379) 9 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 9, .rip] :=
    ((movR64M64Effect_footprint (place___floatscan.pc code 379) 9 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4C, 0x8B, 0x4C, 0x24, 0x10]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place___floatscan.pc code 379) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place___floatscan.pc code 379) 0x4c (by kernel_decide) 1 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(4, 4)]) (p' := place___floatscan.pc code 380) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b146 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 380)

theorem last_b146 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(4, 4)] (place___floatscan.pc code 380)
      [0xDB, 0x2C, 0x24] (t_b146 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b147_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 381) (cmpM8Imm8Effect (π.pc code 381) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 381) (ForAllInputs (DataLoadPre (π.pc code 381) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 381) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 381) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b147_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 147)) (place___floatscan.pc code 381)
      [0x80, 0x7C, 0x24, 0x5B, 0x00] (o_b147_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 382) := by
  have f0 := (spec_807C245B00 (place___floatscan.pc code 381)).facts
  have r0 := (spec_807C245B00 (place___floatscan.pc code 381)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 382) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b147 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 188, RegMap.args [(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 148, RegMap.args [(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b147 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 382)
      [0x0F, 0x85, 0x04, 0x02, 0x00, 0x00] (t_b147 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x85, 0x04, 0x02, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 382) 5 0x204))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 382) 5 0x204))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 188) (fall := place___floatscan.blockAddr code 148) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b148 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 383)

theorem last_b148 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 148)) (place___floatscan.pc code 383)
      [0xDD, 0xD8] (t_b148 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b149 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 384)

theorem last_b149 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 149)) (place___floatscan.pc code 384)
      [0xDD, 0xD8] (t_b149 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b150_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 385) (ForAllInputs (DataStorePre (π.pc code 385) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 385) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 385) 12 (.sib 4 none 0 .none)) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (.nil)

theorem instr_b150_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 150)) (place___floatscan.pc code 385)
      [0x44, 0x89, 0x24, 0x24] (o_b150_0 place___floatscan)
      rmap%[(4, 4), (12, 12)] (place___floatscan.pc code 386) := by
  have f0 := (spec_44892424 (place___floatscan.pc code 385)).facts
  have r0 := (spec_44892424 (place___floatscan.pc code 385)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4), (12, 12)]) (p' := place___floatscan.pc code 386) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b150 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 386)

theorem last_b150 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(4, 4), (12, 12)] (place___floatscan.pc code 386)
      [0xDB, 0x04, 0x24] (t_b150 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b151 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 387)

theorem last_b151 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 151)) (place___floatscan.pc code 387)
      [0xDD, 0xD8] (t_b151 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b152_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 388) (ForAllInputs (DataStorePre (π.pc code 388) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 388) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 388) 12 (.sib 4 none 0 .none)) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (.nil)

theorem instr_b152_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 152)) (place___floatscan.pc code 388)
      [0x44, 0x89, 0x24, 0x24] (o_b152_0 place___floatscan)
      rmap%[(4, 4), (12, 12)] (place___floatscan.pc code 389) := by
  have f0 := (spec_44892424 (place___floatscan.pc code 388)).facts
  have r0 := (spec_44892424 (place___floatscan.pc code 388)).run cm blockCode
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(4, 4), (12, 12)]) (p' := place___floatscan.pc code 389) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b152 (π : Placement) : Body LinuxUser.KernelData 56 :=
  cutBlock (π.pc code 389)

theorem last_b152 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(4, 4), (12, 12)] (place___floatscan.pc code 389)
      [0xDB, 0x04, 0x24] (t_b152 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b153 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 390)

theorem last_b153 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 153)) (place___floatscan.pc code 390)
      [0xD9, 0xC9] (t_b153 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b154 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 391)

theorem last_b154 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 154)) (place___floatscan.pc code 391)
      [0xD9, 0xC9] (t_b154 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b155_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 392) (testR32R32Effect (π.pc code 392) 3 15 15) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 15] []) (.flag .SF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (testR32R32Effect (π.pc code 392) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.nil))

theorem instr_b155_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 155)) (place___floatscan.pc code 392)
      [0x45, 0x85, 0xFF] (o_b155_0 place___floatscan)
      rmap%[(15, 15), (20, 55)] (place___floatscan.pc code 393) := by
  have f0 := (spec_4585FF (place___floatscan.pc code 392)).facts
  have r0 := (spec_4585FF (place___floatscan.pc code 392)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(15, 15), (20, 55)]) (p' := place___floatscan.pc code 393) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b155 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 158, RegMap.args [(15, 15), (20, 55)] 58⟩ ⟨.local 156, RegMap.args [(15, 15), (20, 55)] 58⟩))

theorem last_b155 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(15, 15), (20, 55)] (place___floatscan.pc code 393)
      [0x78, 0x1F] (t_b155 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x1F])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 393) 8 0x1f))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 393) 8 0x1f))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 158) (fall := place___floatscan.blockAddr code 156) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b156 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 394)

theorem last_b156 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 156)) (place___floatscan.pc code 394)
      [0xD9, 0x05, 0x0A, 0x58, 0x00, 0x00] (t_b156 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b157 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 395)

theorem last_b157 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 157)) (place___floatscan.pc code 395)
      [0xD9, 0xC1] (t_b157 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b158 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 396)

theorem last_b158 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 158)) (place___floatscan.pc code 396)
      [0xDD, 0xD8] (t_b158 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b159_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 397) (movR32R32Effect (π.pc code 397) 3 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 397) (fun s => s.RIP = (π.pc code 397)) (movR32R32Effect (π.pc code 397) 3 13 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b159_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 159)) (place___floatscan.pc code 397)
      [0x41, 0x89, 0xDD] (o_b159_0 place___floatscan)
      rmap%[(3, 3), (13, 55), (14, 14)] (place___floatscan.pc code 398) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 397) (fun s => s.RIP = (place___floatscan.pc code 397)) (movR32R32Effect (place___floatscan.pc code 397) 3 13 3)
      [.gpr 3] [] [.reg 13, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 397) 3 13 3).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xDD]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___floatscan.pc code 397) 0x41 0xdd (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___floatscan.pc code 397) 0x41 0xdd (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (13, 55), (14, 14)]) (p' := place___floatscan.pc code 398) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b159_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 398) (subR32R32Effect (π.pc code 398) 3 13 14) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 14] []) (.reg (.gpr 13))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (subR32R32Effect (π.pc code 398) 3 13 14) (Reg.operands [.gpr 13, .gpr 14] [])) #v[55, 14]
    (.nil))

theorem instr_b159_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(3, 3), (13, 55), (14, 14)] (place___floatscan.pc code 398)
      [0x45, 0x29, 0xF5] (o_b159_1 place___floatscan)
      rmap%[(3, 3), (13, 57), (14, 14)] (place___floatscan.pc code 399) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 398) (fun s => s.RIP = (place___floatscan.pc code 398)) (subR32R32Effect (place___floatscan.pc code 398) 3 13 14)
      [.gpr 13, .gpr 14] [] [.reg 13, .flags, .rip] :=
    ((subR32R32Effect_footprint (place___floatscan.pc code 398) 3 13 14).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x29, 0xF5]) f1
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_rex_effect_step (place___floatscan.pc code 398) 0x45 0xf5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_rex_effect_exact (place___floatscan.pc code 398) 0x45 0xf5 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(3, 3), (13, 57), (14, 14)]) (p' := place___floatscan.pc code 399) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b159_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 399) (addR32Imm8Effect (π.pc code 399) 4 13 0x20) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 399) (addR32Imm8Effect (π.pc code 399) 4 13 0x20) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 399) (fun s => s.RIP = (π.pc code 399)) (addR32Imm8Effect (π.pc code 399) 4 13 0x20) (Reg.operands [.gpr 13] [])) #v[57]
    (.nil)))

theorem instr_b159_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(3, 3), (13, 57), (14, 14)] (place___floatscan.pc code 399)
      [0x41, 0x83, 0xC5, 0x20] (o_b159_2 place___floatscan)
      rmap%[(3, 3), (13, 59), (14, 14), (20, 60)] (place___floatscan.pc code 400) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 399) (fun s => s.RIP = (place___floatscan.pc code 399)) (addR32Imm8Effect (place___floatscan.pc code 399) 4 13 0x20)
      [.gpr 13] [] [.reg 13, .flags, .rip] :=
    ((addR32Imm8Effect_footprint (place___floatscan.pc code 399) 4 13 0x20).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xC5, 0x20]) f2
    (fun tsc pf => (StepEffectAt.of_model (add_r32_imm8_rex_effect_step (place___floatscan.pc code 399) 0x41 0xc5 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r32_imm8_rex_effect_exact (place___floatscan.pc code 399) 0x41 0xc5 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 13)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(3, 3), (13, 59), (14, 14), (20, 60)]) (p' := place___floatscan.pc code 400) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.__floatscan
