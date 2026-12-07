/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Instructions.Sse
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Lock
import LinuxUserProofs.Lift.Seg
import ProvableZdr.Llama2c.Img.Fn.copysignl
import ProvableZdr.Llama2c.Img.Link
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Sections
import X86Proofs.VM.Blocks
import X86Proofs.VM.Instrs

namespace ProvableZdr.Llama2c.Img.Fn.copysignl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def o_b0_0 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 55 57 :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 0) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 0) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b0_0 (cm blockCode : CodeMap) :
    InstrStepOn (n := 55) engineMachine cm blockCode (entryMap (live 0)) (place_copysignl.pc code 0)
      [0x8B, 0x54, 0x24, 0x10] (o_b0_0 place_copysignl)
      rmap%[(2, 55), (4, 4)] (place_copysignl.pc code 1) := by
  have f0 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 0) (ForAllInputs (DataLoadPre (place_copysignl.pc code 0) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((place_copysignl.pc code 0) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (place_copysignl.pc code 0) 2 (.sib 4 none 0 (.d8 0x10)))
      [.gpr 4] [] [.reg 2, .rip] :=
    ((movR32M32LowEffect_footprint (place_copysignl.pc code 0) 2 (.sib 4 none 0 (.d8 0x10))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r0 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x8B, 0x54, 0x24, 0x10]) f0
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data (place_copysignl.pc code 0) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data (place_copysignl.pc code 0) 2 (.sib 4 none 0 (.d8 0x10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 55) (InstrInsideOn.out (n := 55) f0 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 56) (ρ' := rmap%[(2, 55), (4, 4)]) (p' := place_copysignl.pc code 1) f0 r0 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_1 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 57 59 :=
  .letOp (n := 57) (.out (π.pc code 1) (movR64M64Effect (π.pc code 1) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b0_1 (cm blockCode : CodeMap) :
    InstrStepOn (n := 57) engineMachine cm blockCode rmap%[(2, 55), (4, 4)] (place_copysignl.pc code 1)
      [0x48, 0x8B, 0x44, 0x24, 0x08] (o_b0_1 place_copysignl)
      rmap%[(0, 57), (2, 55), (4, 4)] (place_copysignl.pc code 2) := by
  have f1 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 1) (ForAllInputs (DataLoadPre (place_copysignl.pc code 1) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((place_copysignl.pc code 1) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (place_copysignl.pc code 1) 0 (.sib 4 none 0 (.d8 0x8)))
      [.gpr 4] [] [.reg 0, .rip] :=
    ((movR64M64Effect_footprint (place_copysignl.pc code 1) 0 (.sib 4 none 0 (.d8 0x8))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r1 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x8B, 0x44, 0x24, 0x08]) f1
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data (place_copysignl.pc code 1) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data (place_copysignl.pc code 1) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0x8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 57) (InstrInsideOn.out (n := 57) f1 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 58) (ρ' := rmap%[(0, 57), (2, 55), (4, 4)]) (p' := place_copysignl.pc code 2) f1 r1 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_2 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 59 60 :=
  .letOp (n := 59) (.exec (π.pc code 2) (ForAllInputs (DataStorePre (π.pc code 2) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 2) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 2) 2 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[55, 4]
    (.nil)

theorem instr_b0_2 (cm blockCode : CodeMap) :
    InstrStepOn (n := 59) engineMachine cm blockCode rmap%[(0, 57), (2, 55), (4, 4)] (place_copysignl.pc code 2)
      [0x89, 0x54, 0x24, 0xF0] (o_b0_2 place_copysignl)
      rmap%[(0, 57), (2, 55), (4, 4)] (place_copysignl.pc code 3) := by
  have f2 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 2) (ForAllInputs (DataStorePre (place_copysignl.pc code 2) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((place_copysignl.pc code 2) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (place_copysignl.pc code 2) 2 (.sib 4 none 0 (.d8 0xf0)))
      [.gpr 2, .gpr 4] [] [.rip] :=
    ((movM32R32LowEffect_footprint (place_copysignl.pc code 2) 2 (.sib 4 none 0 (.d8 0xf0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r2 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x89, 0x54, 0x24, 0xF0]) f2
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_copysignl.pc code 2) 2 (.sib 4 none 0 (.d8 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_copysignl.pc code 2) 2 (.sib 4 none 0 (.d8 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 59) (InstrInsideOn.exec (n := 59) (ρ' := rmap%[(0, 57), (2, 55), (4, 4)]) (p' := place_copysignl.pc code 3) f2 r2 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_3 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 60 61 :=
  .letOp (n := 60) (.exec (π.pc code 3) (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((π.pc code 3) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 3) 0 (.sib 4 none 0 (.d8 0xe8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[57, 4]
    (.nil)

theorem instr_b0_3 (cm blockCode : CodeMap) :
    InstrStepOn (n := 60) engineMachine cm blockCode rmap%[(0, 57), (2, 55), (4, 4)] (place_copysignl.pc code 3)
      [0x48, 0x89, 0x44, 0x24, 0xE8] (o_b0_3 place_copysignl)
      rmap%[(0, 57), (2, 55), (4, 4)] (place_copysignl.pc code 4) := by
  have f3 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 3) (ForAllInputs (DataStorePre (place_copysignl.pc code 3) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xe8)) s ((place_copysignl.pc code 3) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (place_copysignl.pc code 3) 0 (.sib 4 none 0 (.d8 0xe8)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM64R64Effect_footprint (place_copysignl.pc code 3) 0 (.sib 4 none 0 (.d8 0xe8))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r3 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0x44, 0x24, 0xE8]) f3
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_copysignl.pc code 3) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xe8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_copysignl.pc code 3) 0x48 (by kernel_decide) 0 (.sib 4 none 0 (.d8 0xe8)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 60) (InstrInsideOn.exec (n := 60) (ρ' := rmap%[(0, 57), (2, 55), (4, 4)]) (p' := place_copysignl.pc code 4) f3 r3 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def o_b0_4 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 61 63 :=
  .letOp (n := 61) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.nil))

theorem instr_b0_4 (cm blockCode : CodeMap) :
    InstrStepOn (n := 61) engineMachine cm blockCode rmap%[(0, 57), (2, 55), (4, 4)] (place_copysignl.pc code 4)
      [0x48, 0x89, 0xD0] (o_b0_4 place_copysignl)
      rmap%[(0, 61), (2, 55), (4, 4)] (place_copysignl.pc code 5) := by
  have f4 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 4) (fun s => s.RIP = (place_copysignl.pc code 4)) (movR64R64Effect (place_copysignl.pc code 4) 0 2)
      [.gpr 2] [] [.reg 0, .rip] :=
    ((movR64R64Effect_footprint (place_copysignl.pc code 4) 0 2).facts pre_rip)
  have r4 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x48, 0x89, 0xD0]) f4
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step (place_copysignl.pc code 4) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact (place_copysignl.pc code 4) 0x48 0xd0 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 61) (InstrInsideOn.out (n := 61) f4 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 62) (ρ' := rmap%[(0, 61), (2, 55), (4, 4)]) (p' := place_copysignl.pc code 5) f4 r4 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_5 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 63 65 :=
  .letOp (n := 63) (.out (π.pc code 5) (movzxR32M16Effect (π.pc code 5) 5 2 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 5) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 5) 5 2 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.nil))

theorem instr_b0_5 (cm blockCode : CodeMap) :
    InstrStepOn (n := 63) engineMachine cm blockCode rmap%[(0, 61), (2, 55), (4, 4)] (place_copysignl.pc code 5)
      [0x0F, 0xB7, 0x54, 0x24, 0x20] (o_b0_5 place_copysignl)
      rmap%[(0, 61), (2, 63), (4, 4)] (place_copysignl.pc code 6) := by
  have f5 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 5) (ForAllInputs (DataLoadPre (place_copysignl.pc code 5) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((place_copysignl.pc code 5) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (place_copysignl.pc code 5) 5 2 (.sib 4 none 0 (.d8 0x20)))
      [.gpr 4] [] [.reg 2, .rip] :=
    ((movzxR32M16Effect_footprint (place_copysignl.pc code 5) 5 2 (.sib 4 none 0 (.d8 0x20))).facts (ForAllInputs.of_stateOf (DataLoadPre.of_addr rfl)))
  have r5 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x0F, 0xB7, 0x54, 0x24, 0x20]) f5
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m16_effect_step_data (place_copysignl.pc code 5) 2 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m16_effect_exact_data (place_copysignl.pc code 5) 2 (.sib 4 none 0 (.d8 0x20)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 63) (InstrInsideOn.out (n := 63) f5 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 64) (ρ' := rmap%[(0, 61), (2, 63), (4, 4)]) (p' := place_copysignl.pc code 6) f5 r5 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_6 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 65 67 :=
  .letOp (n := 65) (.out (π.pc code 6) (andAxImm16Effect (π.pc code 6) 0x7fff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (andAxImm16Effect (π.pc code 6) 0x7fff) (Reg.operands [.gpr 0] [])) #v[61]
    (.nil))

theorem instr_b0_6 (cm blockCode : CodeMap) :
    InstrStepOn (n := 65) engineMachine cm blockCode rmap%[(0, 61), (2, 63), (4, 4)] (place_copysignl.pc code 6)
      [0x66, 0x25, 0xFF, 0x7F] (o_b0_6 place_copysignl)
      rmap%[(0, 65), (2, 63), (4, 4)] (place_copysignl.pc code 7) := by
  have f6 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 6) (fun s => s.RIP = (place_copysignl.pc code 6)) (andAxImm16Effect (place_copysignl.pc code 6) 0x7fff)
      [.gpr 0] [] [.reg 0, .flags, .rip] :=
    ((andAxImm16Effect_footprint (place_copysignl.pc code 6) 0x7fff).facts pre_rip)
  have r6 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x25, 0xFF, 0x7F]) f6
    (fun tsc pf => (StepEffectAt.of_model (and_ax_imm16_effect_step (place_copysignl.pc code 6) 0x7fff) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_ax_imm16_effect_exact (place_copysignl.pc code 6) 0x7fff) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 65) (InstrInsideOn.out (n := 65) f6 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 66) (ρ' := rmap%[(0, 65), (2, 63), (4, 4)]) (p' := place_copysignl.pc code 7) f6 r6 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_7 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 67 69 :=
  .letOp (n := 67) (.out (π.pc code 7) (andR16Imm16Effect (π.pc code 7) 5 2 0x8000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (andR16Imm16Effect (π.pc code 7) 5 2 0x8000) (Reg.operands [.gpr 2] [])) #v[63]
    (.nil))

theorem instr_b0_7 (cm blockCode : CodeMap) :
    InstrStepOn (n := 67) engineMachine cm blockCode rmap%[(0, 65), (2, 63), (4, 4)] (place_copysignl.pc code 7)
      [0x66, 0x81, 0xE2, 0x00, 0x80] (o_b0_7 place_copysignl)
      rmap%[(0, 65), (2, 67), (4, 4)] (place_copysignl.pc code 8) := by
  have f7 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 7) (fun s => s.RIP = (place_copysignl.pc code 7)) (andR16Imm16Effect (place_copysignl.pc code 7) 5 2 0x8000)
      [.gpr 2] [] [.reg 2, .flags, .rip] :=
    ((andR16Imm16Effect_footprint (place_copysignl.pc code 7) 5 2 0x8000).facts pre_rip)
  have r7 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x81, 0xE2, 0x00, 0x80]) f7
    (fun tsc pf => (StepEffectAt.of_model (and_r16_imm16_effect_step (place_copysignl.pc code 7) 0xe2 0x8000 (by kernel_decide) (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (and_r16_imm16_effect_exact (place_copysignl.pc code 7) 0xe2 0x8000 (by kernel_decide) (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 67) (InstrInsideOn.out (n := 67) f7 (.reg (.gpr 2)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 68) (ρ' := rmap%[(0, 65), (2, 67), (4, 4)]) (p' := place_copysignl.pc code 8) f7 r7 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_8 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 69 71 :=
  .letOp (n := 69) (.out (π.pc code 8) (orR32R32Effect (π.pc code 8) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 67]
    (.letOp (n := 70) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (orR32R32Effect (π.pc code 8) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 67]
    (.nil))

theorem instr_b0_8 (cm blockCode : CodeMap) :
    InstrStepOn (n := 69) engineMachine cm blockCode rmap%[(0, 65), (2, 67), (4, 4)] (place_copysignl.pc code 8)
      [0x09, 0xD0] (o_b0_8 place_copysignl)
      rmap%[(0, 69), (2, 67), (4, 4)] (place_copysignl.pc code 9) := by
  have f8 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 8) (fun s => s.RIP = (place_copysignl.pc code 8)) (orR32R32Effect (place_copysignl.pc code 8) 2 0 2)
      [.gpr 0, .gpr 2] [] [.reg 0, .flags, .rip] :=
    ((orR32R32Effect_footprint (place_copysignl.pc code 8) 2 0 2).facts pre_rip)
  have r8 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x09, 0xD0]) f8
    (fun tsc pf => (StepEffectAt.of_model (or_r32_r32_effect_step (place_copysignl.pc code 8) 0xd0 (by kernel_decide)) tsc pf))
    (fun tsc pf => (StepExactAt.of_model (or_r32_r32_effect_exact (place_copysignl.pc code 8) 0xd0 (by kernel_decide)) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  refine InstrStepOn.ofInside (n := 69) (InstrInsideOn.out (n := 69) f8 (.reg (.gpr 0)) ⟨(by kernel_rfl), (by kernel_decide), (by kernel_decide)⟩ (fun h => nomatch h) (by kernel_rfl) ?_)
  exact InstrInsideOn.exec (n := 70) (ρ' := rmap%[(0, 69), (2, 67), (4, 4)]) (p' := place_copysignl.pc code 9) f8 r8 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl)

noncomputable def o_b0_9 (π : Placement) : Ops (OpOn LinuxUser.KernelData) 71 72 :=
  .letOp (n := 71) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 9) 5 0 (.sib 4 none 0 (.d8 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[69, 4]
    (.nil)

theorem instr_b0_9 (cm blockCode : CodeMap) :
    InstrStepOn (n := 71) engineMachine cm blockCode rmap%[(0, 69), (2, 67), (4, 4)] (place_copysignl.pc code 9)
      [0x66, 0x89, 0x44, 0x24, 0xF0] (o_b0_9 place_copysignl)
      rmap%[(0, 69), (2, 67), (4, 4)] (place_copysignl.pc code 10) := by
  have f9 : InstrFacts (σ := LinuxUser.KernelData) (place_copysignl.pc code 9) (ForAllInputs (DataStorePre (place_copysignl.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf0)) s ((place_copysignl.pc code 9) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (place_copysignl.pc code 9) 5 0 (.sib 4 none 0 (.d8 0xf0)))
      [.gpr 0, .gpr 4] [] [.rip] :=
    ((movM16R16Effect_footprint (place_copysignl.pc code 9) 5 0 (.sib 4 none 0 (.d8 0xf0))).facts (ForAllInputs.of_stateOf (DataStorePre.of_addr rfl)))
  have r9 := engine_runsEffect_of_facts (code := cm) (blockCode := blockCode)
    (ib := [0x66, 0x89, 0x44, 0x24, 0xF0]) f9
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m16_r16_effect_step_data (place_copysignl.pc code 9) 0 (.sib 4 none 0 (.d8 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m16_r16_effect_exact_data (place_copysignl.pc code 9) 0 (.sib 4 none 0 (.d8 0xf0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf))
    (by kernel_decide) (by kernel_decide) (by kernel_decide)
  exact InstrStepOn.ofInside (n := 71) (InstrInsideOn.exec (n := 71) (ρ' := rmap%[(0, 69), (2, 67), (4, 4)]) (p' := place_copysignl.pc code 10) f9 r9 (fun _ _ => (by kernel_rfl))
    (VM.Placement.add_eq_pc _ _ (by kernel_decide)) (by kernel_rfl) (by kernel_rfl))

noncomputable def t_b0 (π : Placement) : Body LinuxUser.KernelData 72 :=
  cutBlock (π.pc code 10)

theorem last_b0 (cm blockCode : CodeMap) :
    InstrLast (n := 72) engineMachine cm blockCode (ReachedV engineMachine cm code place_copysignl ctx (ir place_copysignl)) rmap%[(0, 69), (2, 67), (4, 4)] (place_copysignl.pc code 10)
      [0xDB, 0x6C, 0x24, 0xE8] (t_b0 place_copysignl) :=
  InstrLast.cut

noncomputable def instrs_b0 (π : Placement) : InstrsOn LinuxUser.KernelData Target Target.sig Reg.count :=
  .cons (entryMap (live 0)) (π.pc code 0) [0x8B, 0x54, 0x24, 0x10] (o_b0_0 π)
    (.cons rmap%[(2, 55), (4, 4)] (π.pc code 1) [0x48, 0x8B, 0x44, 0x24, 0x08] (o_b0_1 π)
    (.cons rmap%[(0, 57), (2, 55), (4, 4)] (π.pc code 2) [0x89, 0x54, 0x24, 0xF0] (o_b0_2 π)
    (.cons rmap%[(0, 57), (2, 55), (4, 4)] (π.pc code 3) [0x48, 0x89, 0x44, 0x24, 0xE8] (o_b0_3 π)
    (.cons rmap%[(0, 57), (2, 55), (4, 4)] (π.pc code 4) [0x48, 0x89, 0xD0] (o_b0_4 π)
    (.cons rmap%[(0, 61), (2, 55), (4, 4)] (π.pc code 5) [0x0F, 0xB7, 0x54, 0x24, 0x20] (o_b0_5 π)
    (.cons rmap%[(0, 61), (2, 63), (4, 4)] (π.pc code 6) [0x66, 0x25, 0xFF, 0x7F] (o_b0_6 π)
    (.cons rmap%[(0, 65), (2, 63), (4, 4)] (π.pc code 7) [0x66, 0x81, 0xE2, 0x00, 0x80] (o_b0_7 π)
    (.cons rmap%[(0, 65), (2, 67), (4, 4)] (π.pc code 8) [0x09, 0xD0] (o_b0_8 π)
    (.cons rmap%[(0, 69), (2, 67), (4, 4)] (π.pc code 9) [0x66, 0x89, 0x44, 0x24, 0xF0] (o_b0_9 π)
    (.last rmap%[(0, 69), (2, 67), (4, 4)] (π.pc code 10) [0xDB, 0x6C, 0x24, 0xE8] 0 (t_b0 π)))))))))))

theorem instrs_b0_lockstep (cm blockCode : CodeMap) :
    VM.BlockLockstep engineMachine cm (ReachedV engineMachine cm code place_copysignl ctx (ir place_copysignl)) blockCode (instrs_b0 place_copysignl) :=
  .cons (instr_b0_0 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_1 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_2 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_3 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_4 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_5 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_6 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_7 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_8 cm blockCode) (List.cons_ne_nil _ _)
    (.cons (instr_b0_9 cm blockCode) (List.cons_ne_nil _ _)
    (.last (last_b0 cm blockCode) (List.cons_ne_nil _ _)))))))))))

theorem code_b0 : ∀ x ∈ codeRange (place_copysignl.blockAddr code 0) (instrs_b0 place_copysignl).code, x ∈ ProvableZdr.Llama2c.Img.code :=
  codeRange_sub_section (s := ProvableZdr.Llama2c.Img.load1Section) (.head _) 0xd9ac 46 (by decide +kernel)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl

theorem block_b0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.BlockInstrs engineMachine cm code place_copysignl ctx (ir place_copysignl) 0 (b0 place_copysignl) (instrs_b0 place_copysignl) :=
  ⟨(by kernel_rfl), (by kernel_rfl), (by kernel_rfl), (by kernel_rfl), instrs_b0_lockstep cm _, fun x hx => hcode x (code_b0 x hx)⟩

noncomputable def instrs_from0 : List (InstrsOn LinuxUser.KernelData Target Target.sig Reg.count) :=
  [instrs_b0 place_copysignl]

theorem blocks_from0 (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs.Blocks engineMachine cm code place_copysignl ctx (ir place_copysignl) 0 instrs_from0 :=
  .cons (by kernel_rfl) (block_b0 cm hcode) (.nil (blocks_past place_copysignl))

noncomputable def funcInstrs (cm : CodeMap) (hcode : ∀ x ∈ ProvableZdr.Llama2c.Img.code, x ∈ cm) :
    VM.FuncInstrs engineMachine cm code place_copysignl ctx (ir place_copysignl) :=
  .ofBlocks (blocks_from0 cm hcode) (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.copysignl
