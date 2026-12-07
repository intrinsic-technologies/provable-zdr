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

private theorem spec_31C0 (p : BitVec 64) :
    EngineSpec p [0x31, 0xC0] (fun s => s.RIP = p) (xorR32R32Effect p 2 0 0)
      [] [] [.reg 0, .flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x31, 0xC0]) ?f
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step p 0xc0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact p 0xc0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((xorR32R32Effect_self_footprint p 2 0).facts pre_rip)

private theorem spec_4883BBC000000000 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00] (ForAllInputs (DataLoadPre p (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s (p + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect p 8 64 (.base 3 (.d32 0xc0)) 0x0)
      [.gpr 3] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_imm8_effect_step_data p 0x48 (by kernel_decide) (.base 3 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_imm8_effect_exact_data p 0x48 (by kernel_decide) (.base 3 (.d32 0xc0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpMImm8Effect64_footprint p 8 (.base 3 (.d32 0xc0)) 0x0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))

private theorem spec_48836B0801 (p : BitVec 64) :
    EngineSpec p [0x48, 0x83, 0x6B, 0x08, 0x01] (ForAllInputs (DataRmwPre p (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s (p + BitVec.ofNat 64 5)) 8)) (subMImm8Effect p 5 64 (.base 3 (.d8 0x8)) 0x1)
      [.gpr 3] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0x6B, 0x08, 0x01]) ?f
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (sub_m64_imm8_effect_step_data p 0x48 (by kernel_decide) (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (sub_m64_imm8_effect_exact_data p 0x48 (by kernel_decide) (.base 3 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((subMImm8Effect64_footprint p 5 (.base 3 (.d8 0x8)) 0x1).facts (ForAllInputs.of_stateOf (DataRmwPre.of_addr rfl)))

private theorem spec_4585FF (p : BitVec 64) :
    EngineSpec p [0x45, 0x85, 0xFF] (fun s => s.RIP = p) (testR32R32Effect p 3 15 15)
      [.gpr 15, .gpr 15] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x85, 0xFF]) ?f
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_rex_effect_step p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_rex_effect_exact p 0x45 0xff (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((testR32R32Effect_footprint p 3 15 15).facts pre_rip)

private theorem spec_4898 (p : BitVec 64) :
    EngineSpec p [0x48, 0x98] (fun s => s.RIP = p) (cdqeEffect p 2)
      [.gpr 0] [] [.reg 0, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x98]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cdqe_effect_step p 0x48 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cdqe_effect_exact p 0x48 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cdqeEffect_footprint p 2).facts pre_rip)

private theorem spec_4839C3 (p : BitVec 64) :
    EngineSpec p [0x48, 0x39, 0xC3] (fun s => s.RIP = p) (cmpR64R64Effect p 3 0)
      [.gpr 3, .gpr 0] [] [.flags, .rip] := by
  refine ⟨?f, fun cm blockCode => engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x39, 0xC3]) ?f
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step p 0x48 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact p 0x48 0xc3 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)⟩
  exact ((cmpR64R64Effect_footprint p 3 0).facts pre_rip)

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

noncomputable def t_b159 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 8)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 167, RegMap.args [(3, 3), (13, 59), (14, 14), (20, 60)] 63⟩ ⟨.local 160, RegMap.args [(3, 3), (13, 59), (14, 14), (20, 60)] 63⟩))

theorem last_b159 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (13, 59), (14, 14), (20, 60)] (place___floatscan.pc code 400)
      [0x0F, 0x88, 0x85, 0x00, 0x00, 0x00] (t_b159 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x88, 0x85, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 400) 8 0x85))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 400) 8 0x85))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 167) (fall := place___floatscan.blockAddr code 160) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b160_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 401) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 56) (.out (π.pc code 401) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 57) (.out (π.pc code 401) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (EffectPart.reads (.flag .OF) [.gpr 13] []) (.flag .OF)) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil))))

theorem instr_b160_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 160)) (place___floatscan.pc code 401)
      [0x41, 0x83, 0xFD, 0x3F] (o_b160_0 place___floatscan)
      rmap%[(13, 13), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 402) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 401) (fun s => s.RIP = (place___floatscan.pc code 401)) (cmpR32Imm8Effect (place___floatscan.pc code 401) 4 13 0x3f)
      [.gpr 13] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 401) 4 13 0x3f).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFD, 0x3F]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place___floatscan.pc code 401) 0x41 0xfd 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place___floatscan.pc code 401) 0x41 0xfd 0x3f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(13, 13), (19, 55), (20, 56), (21, 57)]) (p' := place___floatscan.pc code 402) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b160 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 168, RegMap.args [(13, 13), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 161, RegMap.args [(13, 13), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b160 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(13, 13), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 402)
      [0x0F, 0x8F, 0x80, 0x00, 0x00, 0x00] (t_b160 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0x80, 0x00, 0x00, 0x00])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 402) 15 0x80))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 402) 15 0x80))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 168) (fall := place___floatscan.blockAddr code 161) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b161 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 403)

theorem last_b161 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 161)) (place___floatscan.pc code 403)
      [0xDB, 0x7C, 0x24, 0x20] (t_b161 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b162 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 404)

theorem last_b162 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 162)) (place___floatscan.pc code 404)
      [0xDB, 0x6C, 0x24, 0x10] (t_b162 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b163_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 405) (fun s => s.RIP = (π.pc code 405)) (addR64Imm8Effect (π.pc code 405) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b163_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 163)) (place___floatscan.pc code 405)
      [0x48, 0x83, 0xC4, 0x20] (o_b163_0 place___floatscan)
      rmap%[(13, 13)] (place___floatscan.pc code 406) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 405) (fun s => s.RIP = (place___floatscan.pc code 405)) (addR64Imm8Effect (place___floatscan.pc code 405) 4 0x20)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((addR64Imm8Effect_footprint (place___floatscan.pc code 405) 4 0x20).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xC4, 0x20]) f0
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step (place___floatscan.pc code 405) 0x48 0xc4 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact (place___floatscan.pc code 405) 0x48 0xc4 0x20 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(13, 13)]) (p' := place___floatscan.pc code 406) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b163_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 406) (fun s => s.RIP = (π.pc code 406)) (cmpR32Imm8Effect (π.pc code 406) 4 13 0x1f) (Reg.operands [.gpr 13] [])) #v[13]
    (.nil)

theorem instr_b163_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(13, 13)] (place___floatscan.pc code 406)
      [0x41, 0x83, 0xFD, 0x1F] (o_b163_1 place___floatscan)
      rmap%[(13, 13)] (place___floatscan.pc code 407) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 406) (fun s => s.RIP = (place___floatscan.pc code 406)) (cmpR32Imm8Effect (place___floatscan.pc code 406) 4 13 0x1f)
      [.gpr 13] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 406) 4 13 0x1f).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x83, 0xFD, 0x1F]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step (place___floatscan.pc code 406) 0x41 0xfd 0x1f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact (place___floatscan.pc code 406) 0x41 0xfd 0x1f (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(13, 13)]) (p' := place___floatscan.pc code 407) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b163 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 407)

theorem last_b163 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(13, 13)] (place___floatscan.pc code 407)
      [0xDB, 0x6C, 0x24, 0x10] (t_b163 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b164 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 408)

theorem last_b164 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 164)) (place___floatscan.pc code 408)
      [0xD9, 0xEE] (t_b164 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b165_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 409) (testR8Imm8Effect (π.pc code 409) 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 409) (fun s => s.RIP = (π.pc code 409)) (testR8Imm8Effect (π.pc code 409) 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b165_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 165)) (place___floatscan.pc code 409)
      [0x41, 0xF6, 0xC7, 0x01] (o_b165_0 place___floatscan)
      rmap%[(15, 15), (19, 55)] (place___floatscan.pc code 410) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 409) (fun s => s.RIP = (place___floatscan.pc code 409)) (testR8Imm8Effect (place___floatscan.pc code 409) 15 0x1)
      [.gpr 15] [] [.flags, .rip] :=
    ((testR8Imm8Effect_footprint (place___floatscan.pc code 409) 15 0x1).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xF6, 0xC7, 0x01]) f0
    (fun tsc pf => (StepEffectAt.of_model (test_r8_imm8_effect_step (place___floatscan.pc code 409) 0x41 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (test_r8_imm8_effect_exact (place___floatscan.pc code 409) 0x41 0xc7 0x1 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(15, 15), (19, 55)]) (p' := place___floatscan.pc code 410) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b165 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 171, RegMap.args [(15, 15), (19, 55)] 58⟩ ⟨.local 166, RegMap.args [(15, 15), (19, 55)] 58⟩))

theorem last_b165 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(15, 15), (19, 55)] (place___floatscan.pc code 410)
      [0x75, 0x2A] (t_b165 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x2A])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 410) 5 0x2a))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 410) 5 0x2a))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 171) (fall := place___floatscan.blockAddr code 166) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b166 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 411)

theorem last_b166 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 166)) (place___floatscan.pc code 411)
      [0xDD, 0xD9] (t_b166 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b167_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 412) (fun s => s.RIP = (π.pc code 412)) (xorR32R32Effect (π.pc code 412) 3 13 13) (Reg.operands [] [])) #v[]
    (.nil)

theorem instr_b167_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 167)) (place___floatscan.pc code 412)
      [0x45, 0x31, 0xED] (o_b167_0 place___floatscan)
      rmap%[] (place___floatscan.pc code 413) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 412) (fun s => s.RIP = (place___floatscan.pc code 412)) (xorR32R32Effect (place___floatscan.pc code 412) 3 13 13)
      [] [] [.reg 13, .flags, .rip] :=
    ((xorR32R32Effect_self_footprint (place___floatscan.pc code 412) 3 13).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x31, 0xED]) f0
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step (place___floatscan.pc code 412) 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact (place___floatscan.pc code 412) 0x45 0xed (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[]) (p' := place___floatscan.pc code 413) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b167 (_π : Placement) : Body LinuxUser.KernelData 56 :=
  .terminate (.br ⟨.local 161, RegMap.args [] 56⟩)

theorem last_b167 (cm blockCode : CodeMap) :
    InstrLast (n := 56) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[] (place___floatscan.pc code 413)
      [0xEB, 0x80] (t_b167 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xEB, 0x80])
    (fun hl => (jmp_rel8_effect_step_data (place___floatscan.pc code 413) 0x80 (by rw [hl]; decide)))
    (fun hl => (jmp_rel8_effect_exact_data (place___floatscan.pc code 413) 0x80 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 56) r1 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 161) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b168 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 414)

theorem last_b168 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 168)) (place___floatscan.pc code 414)
      [0xD9, 0xEE] (t_b168 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b169 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 415)

theorem last_b169 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 169)) (place___floatscan.pc code 415)
      [0xD9, 0xCA] (t_b169 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b170 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 416)

theorem last_b170 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 170)) (place___floatscan.pc code 416)
      [0xDD, 0xD8] (t_b170 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b171 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 417)

theorem last_b171 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 171)) (place___floatscan.pc code 417)
      [0xDD, 0xD8] (t_b171 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b172 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 418)

theorem last_b172 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 172)) (place___floatscan.pc code 418)
      [0xDC, 0xCA] (t_b172 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b173 (_π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 176, RegMap.args (entryMap (live 173)) 56⟩ ⟨.local 174, RegMap.args (entryMap (live 173)) 56⟩))

theorem last_b173 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 173)) (place___floatscan.pc code 419)
      [0x75, 0x11] (t_b173 place___floatscan) := by
  have r0 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x75, 0x11])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 419) 5 0x11))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 419) 5 0x11))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 55) r0 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 176) (fall := place___floatscan.blockAddr code 174) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b174 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 420)

theorem last_b174 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 174)) (place___floatscan.pc code 420)
      [0xDB, 0x3C, 0x24] (t_b174 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b175 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 421)

theorem last_b175 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 175)) (place___floatscan.pc code 421)
      [0xDB, 0x2C, 0x24] (t_b175 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b176_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 56 :=
  .letOp (n := 55) (.exec (π.pc code 422) (fun s => s.RIP = (π.pc code 422)) (subR64Imm8Effect (π.pc code 422) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)

theorem instr_b176_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 176)) (place___floatscan.pc code 422)
      [0x48, 0x83, 0xEC, 0x10] (o_b176_0 place___floatscan)
      rmap%[(3, 3)] (place___floatscan.pc code 423) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 422) (fun s => s.RIP = (place___floatscan.pc code 422)) (subR64Imm8Effect (place___floatscan.pc code 422) 4 0x10)
      [.gpr 4] [] [.reg 4, .flags, .rip] :=
    ((subR64Imm8Effect_footprint (place___floatscan.pc code 422) 4 0x10).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xEC, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step (place___floatscan.pc code 422) 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact (place___floatscan.pc code 422) 0x48 0xec 0x10 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 55) (InstrInsideOn.exec (n := 55) (ρ' := rmap%[(3, 3)]) (p' := place___floatscan.pc code 423) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b176_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 56 57 :=
  .letOp (n := 56) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (movR32R32Effect (π.pc code 423) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil)

theorem instr_b176_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 56) engineMachine cm blockCode rmap%[(3, 3)] (place___floatscan.pc code 423)
      [0x89, 0xDF] (o_b176_1 place___floatscan)
      rmap%[(3, 3)] (place___floatscan.pc code 424) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 423) (fun s => s.RIP = (place___floatscan.pc code 423)) (movR32R32Effect (place___floatscan.pc code 423) 2 7 3)
      [.gpr 3] [] [.reg 7, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 423) 2 7 3).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0xDF]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step (place___floatscan.pc code 423) 0xdf (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact (place___floatscan.pc code 423) 0xdf (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 56) (InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3)]) (p' := place___floatscan.pc code 424) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b176 (π : Placement) : Body LinuxUser.KernelData 57 :=
  cutBlock (π.pc code 424)

theorem last_b176 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3)] (place___floatscan.pc code 424)
      [0xDB, 0x3C, 0x24] (t_b176 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b177_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 58 :=
  .letOp (n := 55) (.out (π.pc code 425) (popR64Effect (π.pc code 425) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 425) (popR64Effect (π.pc code 425) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 425) (ForAllInputs (DataPopPre (π.pc code 425))) (popR64Effect (π.pc code 425) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil)))

theorem instr_b177_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 177)) (place___floatscan.pc code 425)
      [0x58] (o_b177_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 426) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 425) (ForAllInputs (DataPopPre (place___floatscan.pc code 425))) (popR64Effect (place___floatscan.pc code 425) 1 0)
      [.gpr 4] [] [.reg 0, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___floatscan.pc code 425) 1 0).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x58]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___floatscan.pc code 425) 0x58 (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___floatscan.pc code 425) 0x58 (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 426) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b177_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 58 61 :=
  .letOp (n := 58) (.out (π.pc code 426) (popR64Effect (π.pc code 426) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 426) (popR64Effect (π.pc code 426) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 426) (ForAllInputs (DataPopPre (π.pc code 426))) (popR64Effect (π.pc code 426) 1 2) (Reg.operands [.gpr 4] [])) #v[56]
    (.nil)))

theorem instr_b177_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 58) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (4, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 426)
      [0x5A] (o_b177_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 427) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 426) (ForAllInputs (DataPopPre (place___floatscan.pc code 426))) (popR64Effect (place___floatscan.pc code 426) 1 2)
      [.gpr 4] [] [.reg 2, .reg 4, .rip] :=
    ((popR64Effect_footprint (place___floatscan.pc code 426) 1 2).facts (ForAllInputs.of_stateOf (DataLoadPre.of_stateOf (by lift_reads))))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x5A]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data (place___floatscan.pc code 426) 0x5a (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data (place___floatscan.pc code 426) 0x5a (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 58) (InstrInsideOn.out (n := 58) f1 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 59) f1 (.reg (.gpr 4)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 427) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b177 (_π : Placement) : Body LinuxUser.KernelData 61 :=
  .terminate (.br ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)

theorem last_b177 (cm blockCode : CodeMap) :
    InstrLast (n := 61) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 427)
      [0xE9, 0xD9, 0xF9, 0xFF, 0xFF] (t_b177 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0xD9, 0xF9, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 427) 0xfffff9d9 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 427) 0xfffff9d9 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 61) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 31) (by kernel_rfl) (by kernel_decide)

noncomputable def t_b178 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 428)

theorem last_b178 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 178)) (place___floatscan.pc code 428)
      [0xDD, 0xD9] (t_b178 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b179_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 59 :=
  .letOp (n := 55) (.out (π.pc code 429) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 429) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 429) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 429) (fun s => s.RIP = (π.pc code 429)) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))))

theorem instr_b179_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 179)) (place___floatscan.pc code 429)
      [0x48, 0x83, 0xF9, 0x07] (o_b179_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 430) := by
  have f0 := (spec_4883F907 (place___floatscan.pc code 429)).facts
  have r0 := (spec_4883F907 (place___floatscan.pc code 429)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 56) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 57) f0 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)]) (p' := place___floatscan.pc code 430) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b179 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 188, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 180, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))

theorem last_b179 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)] (place___floatscan.pc code 430)
      [0x7F, 0x66] (t_b179 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x7F, 0x66])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 430) 15 0x66))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 430) 15 0x66))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 188) (fall := place___floatscan.blockAddr code 180) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b180_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 431) (shlR32Effect (π.pc code 431) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 431) (fun s => s.RIP = (π.pc code 431)) (shlR32Effect (π.pc code 431) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.nil))

theorem instr_b180_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 180)) (place___floatscan.pc code 431)
      [0x41, 0xC1, 0xE7, 0x04] (o_b180_0 place___floatscan)
      rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 432) := by
  have f0 := (spec_41C1E704 (place___floatscan.pc code 431)).facts
  have r0 := (spec_41C1E704 (place___floatscan.pc code 431)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 432) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b180_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 432) (leaR64Effect (π.pc code 432) 0 (.base 1 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (leaR64Effect (π.pc code 432) 0 (.base 1 (.d8 0x1))) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b180_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 432)
      [0x48, 0x8D, 0x41, 0x01] (o_b180_1 place___floatscan)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 433) := by
  have f1 := (spec_488D4101 (place___floatscan.pc code 432)).facts
  have r1 := (spec_488D4101 (place___floatscan.pc code 432)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 433) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b180_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 433) (movR32Imm32Effect (π.pc code 433) 5 7 0x2e) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 433) (fun s => s.RIP = (π.pc code 433)) (movR32Imm32Effect (π.pc code 433) 5 7 0x2e) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b180_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 433)
      [0xBF, 0x2E, 0x00, 0x00, 0x00] (o_b180_2 place___floatscan)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 434) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 433) (fun s => s.RIP = (place___floatscan.pc code 433)) (movR32Imm32Effect (place___floatscan.pc code 433) 5 7 0x2e)
      [] [] [.reg 7, .rip] :=
    ((movR32Imm32Effect_footprint (place___floatscan.pc code 433) 5 7 0x2e).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xBF, 0x2E, 0x00, 0x00, 0x00]) f2
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step (place___floatscan.pc code 433) 0xbf (by kernel_decide) 0x2e) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact (place___floatscan.pc code 433) 0xbf (by kernel_decide) 0x2e) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 7)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55)]) (p' := place___floatscan.pc code 434) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b180_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 434) (cmpR64Imm8Effect (π.pc code 434) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 434) (fun s => s.RIP = (π.pc code 434)) (cmpR64Imm8Effect (π.pc code 434) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.nil))

theorem instr_b180_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55)] (place___floatscan.pc code 434)
      [0x48, 0x83, 0xF9, 0x07] (o_b180_3 place___floatscan)
      rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)] (place___floatscan.pc code 435) := by
  have f3 := (spec_4883F907 (place___floatscan.pc code 434)).facts
  have r3 := (spec_4883F907 (place___floatscan.pc code 434)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)]) (p' := place___floatscan.pc code 435) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b180 (_π : Placement) : Body LinuxUser.KernelData 63 :=
  .letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 188, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)] 64⟩ ⟨.local 181, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)] 64⟩))

theorem last_b180 (cm blockCode : CodeMap) :
    InstrLast (n := 63) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)] (place___floatscan.pc code 435)
      [0x74, 0x53] (t_b180 place___floatscan) := by
  have r4 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x74, 0x53])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 435) 4 0x53))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 435) 4 0x53))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 63) r4 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 188) (fall := place___floatscan.blockAddr code 181) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b181_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 436) (cmpR64Imm8Effect (π.pc code 436) 0 0x7) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 436) (fun s => s.RIP = (π.pc code 436)) (cmpR64Imm8Effect (π.pc code 436) 0 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b181_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 181)) (place___floatscan.pc code 436)
      [0x48, 0x83, 0xF8, 0x07] (o_b181_0 place___floatscan)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 437) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 436) (fun s => s.RIP = (place___floatscan.pc code 436)) (cmpR64Imm8Effect (place___floatscan.pc code 436) 0 0x7)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 436) 0 0x7).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0x07]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 436) 0x48 0xf8 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 436) 0x48 0xf8 0x7 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 437) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b181 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 140, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 182, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b181 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 437)
      [0x0F, 0x84, 0xE1, 0xFD, 0xFF, 0xFF] (t_b181 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xE1, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 437) 4 0xfffffde1))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 437) 4 0xfffffde1))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 140) (fall := place___floatscan.blockAddr code 182) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b182_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 438) (cmpR64Imm8Effect (π.pc code 438) 0 0x6) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 438) (fun s => s.RIP = (π.pc code 438)) (cmpR64Imm8Effect (π.pc code 438) 0 0x6) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b182_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 182)) (place___floatscan.pc code 438)
      [0x48, 0x83, 0xF8, 0x06] (o_b182_0 place___floatscan)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 439) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 438) (fun s => s.RIP = (place___floatscan.pc code 438)) (cmpR64Imm8Effect (place___floatscan.pc code 438) 0 0x6)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 438) 0 0x6).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0x06]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 438) 0x48 0xf8 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 438) 0x48 0xf8 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 439) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b182 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 141, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 183, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b182 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 439)
      [0x0F, 0x84, 0xE0, 0xFD, 0xFF, 0xFF] (t_b182 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xE0, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 439) 4 0xfffffde0))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 439) 4 0xfffffde0))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 141) (fall := place___floatscan.blockAddr code 183) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b183_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 440) (cmpR64Imm8Effect (π.pc code 440) 0 0x5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 440) (fun s => s.RIP = (π.pc code 440)) (cmpR64Imm8Effect (π.pc code 440) 0 0x5) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b183_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 183)) (place___floatscan.pc code 440)
      [0x48, 0x83, 0xF8, 0x05] (o_b183_0 place___floatscan)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 441) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 440) (fun s => s.RIP = (place___floatscan.pc code 440)) (cmpR64Imm8Effect (place___floatscan.pc code 440) 0 0x5)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 440) 0 0x5).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0x05]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 440) 0x48 0xf8 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 440) 0x48 0xf8 0x5 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 441) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b183 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 142, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 184, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b183 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 441)
      [0x0F, 0x84, 0xDF, 0xFD, 0xFF, 0xFF] (t_b183 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xDF, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 441) 4 0xfffffddf))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 441) 4 0xfffffddf))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 142) (fall := place___floatscan.blockAddr code 184) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b184_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 442) (cmpR64Imm8Effect (π.pc code 442) 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 442) (fun s => s.RIP = (π.pc code 442)) (cmpR64Imm8Effect (π.pc code 442) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b184_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 184)) (place___floatscan.pc code 442)
      [0x48, 0x83, 0xF8, 0x04] (o_b184_0 place___floatscan)
      rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 443) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 442) (fun s => s.RIP = (place___floatscan.pc code 442)) (cmpR64Imm8Effect (place___floatscan.pc code 442) 0 0x4)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 442) 0 0x4).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0x04]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 442) 0x48 0xf8 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 442) 0x48 0xf8 0x4 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 443) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b184 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 143, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 185, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b184 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 443)
      [0x0F, 0x84, 0xDE, 0xFD, 0xFF, 0xFF] (t_b184 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xDE, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 443) 4 0xfffffdde))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 443) 4 0xfffffdde))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 143) (fall := place___floatscan.blockAddr code 185) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b185_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 444) (leaR64Effect (π.pc code 444) 2 (.base 0 (.d8 0x5))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 444) (fun s => s.RIP = (π.pc code 444)) (leaR64Effect (π.pc code 444) 2 (.base 0 (.d8 0x5))) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b185_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 185)) (place___floatscan.pc code 444)
      [0x48, 0x8D, 0x50, 0x05] (o_b185_0 place___floatscan)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 445) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 444) (fun s => s.RIP = (place___floatscan.pc code 444)) (leaR64Effect (place___floatscan.pc code 444) 2 (.base 0 (.d8 0x5)))
      [.gpr 0] [] [.reg 2, .rip] :=
    ((leaR64Effect_footprint (place___floatscan.pc code 444) 2 (.base 0 (.d8 0x5))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8D, 0x50, 0x05]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___floatscan.pc code 444) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___floatscan.pc code 444) 0x48 (by kernel_decide) 2 (.base 0 (.d8 0x5)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15)]) (p' := place___floatscan.pc code 445) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b185_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 445) (cmpR64Imm8Effect (π.pc code 445) 0 0x3) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 445) (fun s => s.RIP = (π.pc code 445)) (cmpR64Imm8Effect (π.pc code 445) 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b185_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 445)
      [0x48, 0x83, 0xF8, 0x03] (o_b185_1 place___floatscan)
      rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)] (place___floatscan.pc code 446) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 445) (fun s => s.RIP = (place___floatscan.pc code 445)) (cmpR64Imm8Effect (place___floatscan.pc code 445) 0 0x3)
      [.gpr 0] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 445) 0 0x3).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xF8, 0x03]) f1
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 445) 0x48 0xf8 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 445) 0x48 0xf8 0x3 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)]) (p' := place___floatscan.pc code 446) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b185 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 144, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)] 60⟩ ⟨.local 186, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)] 60⟩))

theorem last_b185 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)] (place___floatscan.pc code 446)
      [0x0F, 0x84, 0xD9, 0xFD, 0xFF, 0xFF] (t_b185 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xD9, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 446) 4 0xfffffdd9))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 446) 4 0xfffffdd9))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 144) (fall := place___floatscan.blockAddr code 186) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b186_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 447) (movR32R32Effect (π.pc code 447) 3 8 15) (EffectPart.reads (.reg (.gpr 8)) [.gpr 15] []) (.reg (.gpr 8))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 447) (fun s => s.RIP = (π.pc code 447)) (movR32R32Effect (π.pc code 447) 3 8 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.nil))

theorem instr_b186_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 186)) (place___floatscan.pc code 447)
      [0x45, 0x89, 0xF8] (o_b186_0 place___floatscan)
      rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 448) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 447) (fun s => s.RIP = (place___floatscan.pc code 447)) (movR32R32Effect (place___floatscan.pc code 447) 3 8 15)
      [.gpr 15] [] [.reg 8, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 447) 3 8 15).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x45, 0x89, 0xF8]) f0
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___floatscan.pc code 447) 0x45 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___floatscan.pc code 447) 0x45 0xf8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (14, 14), (15, 15)]) (p' := place___floatscan.pc code 448) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b186_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 448) (xorR32R32Effect (π.pc code 448) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (xorR32R32Effect (π.pc code 448) 2 0 0) (Reg.operands [] [])) #v[]
    (.nil))

theorem instr_b186_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 448)
      [0x31, 0xC0] (o_b186_1 place___floatscan)
      rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 449) := by
  have f1 := (spec_31C0 (place___floatscan.pc code 448)).facts
  have r1 := (spec_31C0 (place___floatscan.pc code 448)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (14, 14), (15, 15)]) (p' := place___floatscan.pc code 449) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b186_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 449) (shlR32Effect (π.pc code 449) 4 8 24) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (shlR32Effect (π.pc code 449) 4 8 24) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.nil))

theorem instr_b186_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 449)
      [0x41, 0xC1, 0xE0, 0x18] (o_b186_2 place___floatscan)
      rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 450) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 449) (fun s => s.RIP = (place___floatscan.pc code 449)) (shlR32Effect (place___floatscan.pc code 449) 4 8 24)
      [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [] [.reg 8, .flags, .rip] :=
    ((shlR32Effect_footprint (place___floatscan.pc code 449) 4 8 24).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0xC1, 0xE0, 0x18]) f2
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_rex_effect_step (place___floatscan.pc code 449) 0x41 0xe0 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_rex_effect_exact (place___floatscan.pc code 449) 0x41 0xe0 0x18 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 8)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15)]) (p' := place___floatscan.pc code 450) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b186_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 450) (cmpR64Imm8Effect (π.pc code 450) 2 0x6) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 450) (fun s => s.RIP = (π.pc code 450)) (cmpR64Imm8Effect (π.pc code 450) 2 0x6) (Reg.operands [.gpr 2] [])) #v[2]
    (.nil))

theorem instr_b186_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15)] (place___floatscan.pc code 450)
      [0x48, 0x83, 0xFA, 0x06] (o_b186_3 place___floatscan)
      rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15), (19, 61)] (place___floatscan.pc code 451) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 450) (fun s => s.RIP = (place___floatscan.pc code 450)) (cmpR64Imm8Effect (place___floatscan.pc code 450) 2 0x6)
      [.gpr 2] [] [.flags, .rip] :=
    ((cmpR64Imm8Effect_footprint (place___floatscan.pc code 450) 2 0x6).facts pre_rip)
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x83, 0xFA, 0x06]) f3
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step (place___floatscan.pc code 450) 0x48 0xfa 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact (place___floatscan.pc code 450) 0x48 0xfa 0x6 (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15), (19, 61)]) (p' := place___floatscan.pc code 451) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b186_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 451) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 451) 4 0 8)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[57, 59, 61]
    (.letOp (n := 64) (.exec (π.pc code 451) (fun s => s.RIP = (π.pc code 451)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 451) 4 0 8)) (Reg.operands [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 59, 61]
    (.nil))

theorem instr_b186_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15), (19, 61)] (place___floatscan.pc code 451)
      [0x41, 0x0F, 0x45, 0xC0] (o_b186_4 place___floatscan)
      rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15), (19, 61)] (place___floatscan.pc code 452) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 451) (fun s => s.RIP = (place___floatscan.pc code 451)) (atFlags (condHolds 5) (cmovR32R32Effect (place___floatscan.pc code 451) 4 0 8))
      [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF] [.reg 0, .rip] :=
    ((cmovR32R32Effect_footprint (place___floatscan.pc code 451) 4 0 8 5).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x0F, 0x45, 0xC0]) f4
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step (place___floatscan.pc code 451) 5 0x41 (by kernel_decide) 0xc0 (by kernel_decide) c)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact (place___floatscan.pc code 451) 5 0x41 (by kernel_decide) 0xc0 (by kernel_decide) c)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15), (19, 61)]) (p' := place___floatscan.pc code 452) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b186 (π : Placement) : Body LinuxUser.KernelData 65 :=
  .letOp (n := 65) (.out (π.pc code 452) (movR32R32Effect (π.pc code 452) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 452) (fun s => s.RIP = (π.pc code 452)) (movR32R32Effect (π.pc code 452) 3 15 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.terminate (.br ⟨.local 187, RegMap.args [(0, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 65), (19, 61)] 67⟩)))

theorem last_b186 (cm blockCode : CodeMap) :
    InstrLast (n := 65) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 15), (19, 61)] (place___floatscan.pc code 452)
      [0x41, 0x89, 0xC7] (t_b186 place___floatscan) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 452) (fun s => s.RIP = (place___floatscan.pc code 452)) (movR32R32Effect (place___floatscan.pc code 452) 3 15 0)
      [.gpr 0] [] [.reg 15, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 452) 3 15 0).facts pre_rip)
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x89, 0xC7]) f5
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___floatscan.pc code 452) 0x41 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___floatscan.pc code 452) 0x41 0xc7 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrLast.ofInside (n := 65) (InstrLastInside.out (n := 65) f5 (.reg (.gpr 15)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 66) (ρ' := rmap%[(0, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 65), (19, 61)]) (p' := (place___floatscan.pc code 453)) f5 r5 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 67) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b187_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 453) (cmpR32Imm8Effect (π.pc code 453) 3 7 0x70) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 453) (fun s => s.RIP = (π.pc code 453)) (cmpR32Imm8Effect (π.pc code 453) 3 7 0x70) (Reg.operands [.gpr 7] [])) #v[7]
    (.nil))

theorem instr_b187_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 187)) (place___floatscan.pc code 453)
      [0x83, 0xFF, 0x70] (o_b187_0 place___floatscan)
      rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 454) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 453) (fun s => s.RIP = (place___floatscan.pc code 453)) (cmpR32Imm8Effect (place___floatscan.pc code 453) 3 7 0x70)
      [.gpr 7] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 453) 3 7 0x70).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFF, 0x70]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___floatscan.pc code 453) 0xff 0x70 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___floatscan.pc code 453) 0xff 0x70 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 454) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b187 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 145, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 188, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b187 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 454)
      [0x0F, 0x84, 0xC5, 0xFD, 0xFF, 0xFF] (t_b187 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0xC5, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 454) 4 0xfffffdc5))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 454) 4 0xfffffdc5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 145) (fall := place___floatscan.blockAddr code 188) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b188_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 455) (cmpMImm8Effect (π.pc code 455) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 455) (ForAllInputs (DataLoadPre (π.pc code 455) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 455) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 455) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b188_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 188)) (place___floatscan.pc code 455)
      [0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00] (o_b188_0 place___floatscan)
      rmap%[(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)] (place___floatscan.pc code 456) := by
  have f0 := (spec_4883BBC000000000 (place___floatscan.pc code 455)).facts
  have r0 := (spec_4883BBC000000000 (place___floatscan.pc code 455)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)]) (p' := place___floatscan.pc code 456) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b188 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 190, RegMap.args [(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)] 58⟩ ⟨.local 189, RegMap.args [(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)] 58⟩))

theorem last_b188 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)] (place___floatscan.pc code 456)
      [0x78, 0x05] (t_b188 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x78, 0x05])
    (fun _ => (jcc_rel8_effect_step (place___floatscan.pc code 456) 8 0x5))
    (fun _ => (jcc_rel8_effect_exact (place___floatscan.pc code 456) 8 0x5))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 190) (fall := place___floatscan.blockAddr code 189) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b189 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.exec (π.pc code 457) (ForAllInputs (DataRmwPre (π.pc code 457) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 457) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 457) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 190, RegMap.args [(3, 3), (9, 9), (14, 14), (15, 15)] 56⟩))

theorem last_b189 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 189)) (place___floatscan.pc code 457)
      [0x48, 0x83, 0x6B, 0x08, 0x01] (t_b189 place___floatscan) := by
  have f0 := (spec_48836B0801 (place___floatscan.pc code 457)).facts
  have r0 := (spec_48836B0801 (place___floatscan.pc code 457)).run cm blockCode
  exact InstrLast.ofInside (n := 55) (InstrLastInside.exec (n := 55) (ρ' := rmap%[(3, 3), (9, 9), (14, 14), (15, 15)]) (p' := (place___floatscan.pc code 458)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 56) (by kernel_rfl) (by kernel_decide)))

noncomputable def t_b190 (π : Placement) : Body LinuxUser.KernelData 55 :=
  .letOp (n := 55) (.out (π.pc code 458) (xorR32R32Effect (π.pc code 458) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 458) (fun s => s.RIP = (π.pc code 458)) (xorR32R32Effect (π.pc code 458) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 191, RegMap.args [(0, 55), (9, 9), (14, 14), (15, 15)] 57⟩)))

theorem last_b190 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 190)) (place___floatscan.pc code 458)
      [0x31, 0xC0] (t_b190 place___floatscan) := by
  have f0 := (spec_31C0 (place___floatscan.pc code 458)).facts
  have r0 := (spec_31C0 (place___floatscan.pc code 458)).run cm blockCode
  refine InstrLast.ofInside (n := 55) (InstrLastInside.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrLastInside.exec (n := 56) (ρ' := rmap%[(0, 55), (9, 9), (14, 14), (15, 15)]) (p' := (place___floatscan.pc code 459)) f0 r0 (fun _ _ => (by kernel_rfl)) (by kernel_rfl) (by kernel_rfl)
    (VM.InstrTail.br (n := 57) (by kernel_rfl) (by kernel_decide))

noncomputable def o_b191_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 459) (testR32R32Effect (π.pc code 459) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 459) (fun s => s.RIP = (π.pc code 459)) (testR32R32Effect (π.pc code 459) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.nil))

theorem instr_b191_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 191)) (place___floatscan.pc code 459)
      [0x45, 0x85, 0xFF] (o_b191_0 place___floatscan)
      rmap%[(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 460) := by
  have f0 := (spec_4585FF (place___floatscan.pc code 459)).facts
  have r0 := (spec_4585FF (place___floatscan.pc code 459)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)]) (p' := place___floatscan.pc code 460) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b191 (_π : Placement) : Body LinuxUser.KernelData 57 :=
  .letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 138, RegMap.args [(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 192, RegMap.args [(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))

theorem last_b191 (cm blockCode : CodeMap) :
    InstrLast (n := 57) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)] (place___floatscan.pc code 460)
      [0x0F, 0x84, 0x5E, 0xFD, 0xFF, 0xFF] (t_b191 place___floatscan) := by
  have r1 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x5E, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 460) 4 0xfffffd5e))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 460) 4 0xfffffd5e))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 57) r1 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 138) (fall := place___floatscan.blockAddr code 192) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b192_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 461) (leaR64Effect (π.pc code 461) 3 (.sib 0 (some 9) 2 (.d8 0xe0))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0, .gpr 9] []) (.reg (.gpr 3))) #v[0, 9]
    (.letOp (n := 56) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (leaR64Effect (π.pc code 461) 3 (.sib 0 (some 9) 2 (.d8 0xe0))) (Reg.operands [.gpr 0, .gpr 9] [])) #v[0, 9]
    (.nil))

theorem instr_b192_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 192)) (place___floatscan.pc code 461)
      [0x4A, 0x8D, 0x5C, 0x88, 0xE0] (o_b192_0 place___floatscan)
      rmap%[(0, 0), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 462) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 461) (fun s => s.RIP = (place___floatscan.pc code 461)) (leaR64Effect (place___floatscan.pc code 461) 3 (.sib 0 (some 9) 2 (.d8 0xe0)))
      [.gpr 0, .gpr 9] [] [.reg 3, .rip] :=
    ((leaR64Effect_footprint (place___floatscan.pc code 461) 3 (.sib 0 (some 9) 2 (.d8 0xe0))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x4A, 0x8D, 0x5C, 0x88, 0xE0]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step (place___floatscan.pc code 461) 0x4a (by kernel_decide) 3 (.sib 0 (some 9) 2 (.d8 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact (place___floatscan.pc code 461) 0x4a (by kernel_decide) 3 (.sib 0 (some 9) 2 (.d8 0xe0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 3)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (3, 55), (9, 9), (14, 14)]) (p' := place___floatscan.pc code 462) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b192_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 462) (movR32R32Effect (π.pc code 462) 3 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 462) (fun s => s.RIP = (π.pc code 462)) (movR32R32Effect (π.pc code 462) 3 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b192_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 0), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 462)
      [0x44, 0x89, 0xF0] (o_b192_1 place___floatscan)
      rmap%[(0, 57), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 463) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 462) (fun s => s.RIP = (place___floatscan.pc code 462)) (movR32R32Effect (place___floatscan.pc code 462) 3 0 14)
      [.gpr 14] [] [.reg 0, .rip] :=
    ((movR32R32Effect_footprint (place___floatscan.pc code 462) 3 0 14).facts pre_rip)
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x44, 0x89, 0xF0]) f1
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step (place___floatscan.pc code 462) 0x44 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact (place___floatscan.pc code 462) 0x44 0xf0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (3, 55), (9, 9), (14, 14)]) (p' := place___floatscan.pc code 463) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b192_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 61 :=
  .letOp (n := 59) (.out (π.pc code 463) (negR32Effect (π.pc code 463) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 463) (fun s => s.RIP = (π.pc code 463)) (negR32Effect (π.pc code 463) 2 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.nil))

theorem instr_b192_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 463)
      [0xF7, 0xD8] (o_b192_2 place___floatscan)
      rmap%[(0, 59), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 464) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 463) (fun s => s.RIP = (place___floatscan.pc code 463)) (negR32Effect (place___floatscan.pc code 463) 2 0)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((negR32Effect_footprint (place___floatscan.pc code 463) 2 0).facts pre_rip)
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0xF7, 0xD8]) f2
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step (place___floatscan.pc code 463) 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact (place___floatscan.pc code 463) 0xd8 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 59), (3, 55), (9, 9), (14, 14)]) (p' := place___floatscan.pc code 464) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b192_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 464) (cdqeEffect (π.pc code 464) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 464) (fun s => s.RIP = (π.pc code 464)) (cdqeEffect (π.pc code 464) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.nil))

theorem instr_b192_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 59), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 464)
      [0x48, 0x98] (o_b192_3 place___floatscan)
      rmap%[(0, 61), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 465) := by
  have f3 := (spec_4898 (place___floatscan.pc code 464)).facts
  have r3 := (spec_4898 (place___floatscan.pc code 464)).run cm blockCode
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f3 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (3, 55), (9, 9), (14, 14)]) (p' := place___floatscan.pc code 465) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b192_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 67 :=
  .letOp (n := 63) (.out (π.pc code 465) (cmpR64R64Effect (π.pc code 465) 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[55, 61]
    (.letOp (n := 64) (.out (π.pc code 465) (cmpR64R64Effect (π.pc code 465) 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[55, 61]
    (.letOp (n := 65) (.out (π.pc code 465) (cmpR64R64Effect (π.pc code 465) 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[55, 61]
    (.letOp (n := 66) (.exec (π.pc code 465) (fun s => s.RIP = (π.pc code 465)) (cmpR64R64Effect (π.pc code 465) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[55, 61]
    (.nil))))

theorem instr_b192_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (3, 55), (9, 9), (14, 14)] (place___floatscan.pc code 465)
      [0x48, 0x39, 0xC3] (o_b192_4 place___floatscan)
      rmap%[(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)] (place___floatscan.pc code 466) := by
  have f4 := (spec_4839C3 (place___floatscan.pc code 465)).facts
  have r4 := (spec_4839C3 (place___floatscan.pc code 465)).run cm blockCode
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f4 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 64) f4 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  refine InstrInsideOn.out (n := 65) f4 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)]) (p' := place___floatscan.pc code 466) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b192 (_π : Placement) : Body LinuxUser.KernelData 67 :=
  .letOp (n := 67) (.pure (condOp 15)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 149, RegMap.args [(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)] 68⟩ ⟨.local 193, RegMap.args [(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)] 68⟩))

theorem last_b192 (cm blockCode : CodeMap) :
    InstrLast (n := 67) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)] (place___floatscan.pc code 466)
      [0x0F, 0x8F, 0xD4, 0xFD, 0xFF, 0xFF] (t_b192 place___floatscan) := by
  have r5 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8F, 0xD4, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 466) 15 0xfffffdd4))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 466) 15 0xfffffdd4))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 67) r5 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 149) (fall := place___floatscan.blockAddr code 193) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b193_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 467) (leaR32Effect (π.pc code 467) 4 0 (.base 14 (.d8 0x80))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 467) (fun s => s.RIP = (π.pc code 467)) (leaR32Effect (π.pc code 467) 4 0 (.base 14 (.d8 0x80))) (Reg.operands [.gpr 14] [])) #v[14]
    (.nil))

theorem instr_b193_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 193)) (place___floatscan.pc code 467)
      [0x41, 0x8D, 0x46, 0x80] (o_b193_0 place___floatscan)
      rmap%[(0, 55), (3, 3), (14, 14)] (place___floatscan.pc code 468) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 467) (fun s => s.RIP = (place___floatscan.pc code 467)) (leaR32Effect (place___floatscan.pc code 467) 4 0 (.base 14 (.d8 0x80)))
      [.gpr 14] [] [.reg 0, .rip] :=
    ((leaR32Effect_footprint (place___floatscan.pc code 467) 4 0 (.base 14 (.d8 0x80))).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x41, 0x8D, 0x46, 0x80]) f0
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step (place___floatscan.pc code 467) 0x41 (by kernel_decide) 0 (.base 14 (.d8 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact (place___floatscan.pc code 467) 0x41 (by kernel_decide) 0 (.base 14 (.d8 0x80)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (3, 3), (14, 14)]) (p' := place___floatscan.pc code 468) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b193_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 468) (cdqeEffect (π.pc code 468) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 468) (fun s => s.RIP = (π.pc code 468)) (cdqeEffect (π.pc code 468) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.nil))

theorem instr_b193_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (3, 3), (14, 14)] (place___floatscan.pc code 468)
      [0x48, 0x98] (o_b193_1 place___floatscan)
      rmap%[(0, 57), (3, 3), (14, 14)] (place___floatscan.pc code 469) := by
  have f1 := (spec_4898 (place___floatscan.pc code 468)).facts
  have r1 := (spec_4898 (place___floatscan.pc code 468)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (3, 3), (14, 14)]) (p' := place___floatscan.pc code 469) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b193_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 62 :=
  .letOp (n := 59) (.out (π.pc code 469) (cmpR64R64Effect (π.pc code 469) 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 57]
    (.letOp (n := 60) (.out (π.pc code 469) (cmpR64R64Effect (π.pc code 469) 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 57]
    (.letOp (n := 61) (.exec (π.pc code 469) (fun s => s.RIP = (π.pc code 469)) (cmpR64R64Effect (π.pc code 469) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 57]
    (.nil)))

theorem instr_b193_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (3, 3), (14, 14)] (place___floatscan.pc code 469)
      [0x48, 0x39, 0xC3] (o_b193_2 place___floatscan)
      rmap%[(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)] (place___floatscan.pc code 470) := by
  have f2 := (spec_4839C3 (place___floatscan.pc code 469)).facts
  have r2 := (spec_4839C3 (place___floatscan.pc code 469)).run cm blockCode
  refine InstrStepOn.ofInside (n := 59) (InstrInsideOn.out (n := 59) f2 (.flag .SF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  refine InstrInsideOn.out (n := 60) f2 (.flag .OF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_
  exact InstrInsideOn.exec (n := 61) (ρ' := rmap%[(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)]) (p' := place___floatscan.pc code 470) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b193 (_π : Placement) : Body LinuxUser.KernelData 62 :=
  .letOp (n := 62) (.pure (condOp 12)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 151, RegMap.args [(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)] 63⟩ ⟨.local 194, RegMap.args [(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)] 63⟩))

theorem last_b193 (cm blockCode : CodeMap) :
    InstrLast (n := 62) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)] (place___floatscan.pc code 470)
      [0x0F, 0x8C, 0xE8, 0xFD, 0xFF, 0xFF] (t_b193 place___floatscan) := by
  have r3 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x8C, 0xE8, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 470) 12 0xfffffde8))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 470) 12 0xfffffde8))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 62) r3 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 151) (fall := place___floatscan.blockAddr code 194) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def t_b194 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 471)

theorem last_b194 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 194)) (place___floatscan.pc code 471)
      [0xD9, 0xE8] (t_b194 place___floatscan) :=
  InstrLast.cut

noncomputable def t_b195 (π : Placement) : Body LinuxUser.KernelData 55 :=
  cutBlock (π.pc code 472)

theorem last_b195 (cm blockCode : CodeMap) :
    InstrLast (n := 55) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) (entryMap (live 195)) (place___floatscan.pc code 472)
      [0xDD, 0xD8] (t_b195 place___floatscan) :=
  InstrLast.cut

noncomputable def o_b196_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 473) (cmpM8Imm8Effect (π.pc code 473) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 473) (ForAllInputs (DataLoadPre (π.pc code 473) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 473) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 473) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b196_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 196)) (place___floatscan.pc code 473)
      [0x80, 0x7C, 0x24, 0x5B, 0x00] (o_b196_0 place___floatscan)
      rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 474) := by
  have f0 := (spec_807C245B00 (place___floatscan.pc code 473)).facts
  have r0 := (spec_807C245B00 (place___floatscan.pc code 473)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 474) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b196_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 474) (movR64M64Effect (π.pc code 474) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 474) (ForAllInputs (DataLoadPre (π.pc code 474) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 474) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 474) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.nil))

theorem instr_b196_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 474)
      [0x48, 0x8B, 0x43, 0x08] (o_b196_1 place___floatscan)
      rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 475) := by
  have f1 := (spec_488B4308 (place___floatscan.pc code 474)).facts
  have r1 := (spec_488B4308 (place___floatscan.pc code 474)).run cm blockCode
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 475) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def t_b196 (_π : Placement) : Body LinuxUser.KernelData 59 :=
  .letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 135, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 197, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))

theorem last_b196 (cm blockCode : CodeMap) :
    InstrLast (n := 59) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 475)
      [0x0F, 0x84, 0x00, 0xFD, 0xFF, 0xFF] (t_b196 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0x84, 0x00, 0xFD, 0xFF, 0xFF])
    (fun _ => (jcc_rel32_effect_step (place___floatscan.pc code 475) 4 0xfffffd00))
    (fun _ => (jcc_rel32_effect_exact (place___floatscan.pc code 475) 4 0xfffffd00))
    (fun _ _ h _ _ _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jcc (n := 59) r2 (fun _ h _ _ => ⟨h, fun _ => by rw [memoryLimit_memoryModel]; decide⟩) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (taken := place___floatscan.blockAddr code 135) (fall := place___floatscan.blockAddr code 197) (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by kernel_decide) (by kernel_decide)

noncomputable def o_b197_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 476) (subR64Imm8Effect (π.pc code 476) 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 476) (fun s => s.RIP = (π.pc code 476)) (subR64Imm8Effect (π.pc code 476) 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.nil))

theorem instr_b197_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 197)) (place___floatscan.pc code 476)
      [0x48, 0x83, 0xE8, 0x03] (o_b197_0 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 477) := by
  have f0 := (spec_4883E803 (place___floatscan.pc code 476)).facts
  have r0 := (spec_4883E803 (place___floatscan.pc code 476)).run cm blockCode
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 477) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b197_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 58 :=
  .letOp (n := 57) (.exec (π.pc code 477) (ForAllInputs (DataStorePre (π.pc code 477) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 477) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 477) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.nil)

theorem instr_b197_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 477)
      [0x48, 0x89, 0x43, 0x08] (o_b197_1 place___floatscan)
      rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 478) := by
  have f1 := (spec_48894308 (place___floatscan.pc code 477)).facts
  have r1 := (spec_48894308 (place___floatscan.pc code 477)).run cm blockCode
  exact InstrStepOn.ofInside (n := 57) (InstrInsideOn.exec (n := 57) (ρ' := rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 478) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b197 (_π : Placement) : Body LinuxUser.KernelData 58 :=
  .terminate (.br ⟨.local 139, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩)

theorem last_b197 (cm blockCode : CodeMap) :
    InstrLast (n := 58) engineMachine cm blockCode (ReachedV engineMachine cm code place___floatscan ctx (ir place___floatscan)) rmap%[(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 478)
      [0xE9, 0x09, 0xFD, 0xFF, 0xFF] (t_b197 place___floatscan) := by
  have r2 := engine_runsEffect_models (L := []) (code := cm) (blockCode := blockCode)
    (ib := [0xE9, 0x09, 0xFD, 0xFF, 0xFF])
    (fun hl => (jmp_rel32_effect_step_data (place___floatscan.pc code 478) 0xfffffd09 (by rw [hl]; decide)))
    (fun hl => (jmp_rel32_effect_exact_data (place___floatscan.pc code 478) 0xfffffd09 (by rw [hl]; decide)))
    (fun _ _ h _ _ _ _ => h) (fun _ _ => (by kernel_rfl)) (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact VM.InstrLast.jmp (n := 58) r2 (fun _ h _ _ => h) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl)) (fun _ => (by kernel_rfl))
    (target := place___floatscan.blockAddr code 139) (by kernel_rfl) (by kernel_decide)

noncomputable def o_b198_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 479) (cmpR32Imm8Effect (π.pc code 479) 3 6 0x30) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 479) (fun s => s.RIP = (π.pc code 479)) (cmpR32Imm8Effect (π.pc code 479) 3 6 0x30) (Reg.operands [.gpr 6] [])) #v[6]
    (.nil))

theorem instr_b198_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 198)) (place___floatscan.pc code 479)
      [0x83, 0xFE, 0x30] (o_b198_0 place___floatscan)
      rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] (place___floatscan.pc code 480) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place___floatscan.pc code 479) (fun s => s.RIP = (place___floatscan.pc code 479)) (cmpR32Imm8Effect (place___floatscan.pc code 479) 3 6 0x30)
      [.gpr 6] [] [.flags, .rip] :=
    ((cmpR32Imm8Effect_footprint (place___floatscan.pc code 479) 3 6 0x30).facts pre_rip)
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x83, 0xFE, 0x30]) f0
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step (place___floatscan.pc code 479) 0xfe 0x30 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact (place___floatscan.pc code 479) 0xfe 0x30 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.flag .ZF) (fun _ => (by kernel_rfl)) (fun _ _ _ => (by kernel_rfl)) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)]) (p' := place___floatscan.pc code 480) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

end ProvableZdr.Llama2c.Img.Fn.__floatscan
