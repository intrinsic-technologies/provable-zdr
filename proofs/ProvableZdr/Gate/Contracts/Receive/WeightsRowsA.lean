import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.M8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.MImm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Imul.Generated.RR.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Movzx.Generated.RR8.Triple
import X86Proofs.Instructions.Neg.Generated.R.Triple
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Pop.Triple
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.Imm8.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Img.Fn.f_400160
import ProvableZdr.Gate.Img.Fn.f_400220
import ProvableZdr.Gate.Img.Fn.f_400980
import ProvableZdr.Gate.Img.Fn.f_4066d0
import ProvableZdr.Gate.Img.Fn.f_406720
import ProvableZdr.Gate.Img.Fn.f_406820

namespace ProvableZdr.Gate.Proof.Receive.WeightsRowsA
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup

local macro "effect_400160 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400160.fn,Img.place_f_400160⟩,$blk,$idx,($body Img.place_f_400160)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_400220 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400220.fn,Img.place_f_400220⟩,$blk,$idx,($body Img.place_f_400220)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_400980 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,$blk,$idx,($body Img.place_f_400980)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_4066d0 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4066d0.fn,Img.place_f_4066d0⟩,$blk,$idx,($body Img.place_f_4066d0)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_406720 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_406720.fn,Img.place_f_406720⟩,$blk,$idx,($body Img.place_f_406720)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_406820 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_406820.fn,Img.place_f_406820⟩,$blk,$idx,($body Img.place_f_406820)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

theorem step_of_row (row : GateEffectSite) {next : BitVec 64}
    (rip : ∀ st, (row.effect st).rip = next)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = next := by
  obtain ⟨holds, ext⟩ := row.step m active atPC step
  refine ⟨?_, holds.rip.trans (rip _)⟩
  obtain ⟨cur, user⟩ := active
  exact ⟨by rw [ext]; exact cur, by rw [ext]; exact user⟩

noncomputable def row400160 : GateEffectSite :=
  effect_400160 0x400160, [0x45, 0x31, 0xd2], 3, 0, 0, Img.Fn.f_400160.b0, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400160 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400160 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400160 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400160) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400163 :=
  step_of_row row400160 (next := 0x400163) (fun _ => rfl) m active atPC step

noncomputable def row400163 : GateEffectSite :=
  effect_400160 0x400163, [0x45, 0x31, 0xc0], 3, 0, 1, Img.Fn.f_400160.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400163 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400163 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400163 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400163) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400166 :=
  step_of_row row400163 (next := 0x400166) (fun _ => rfl) m active atPC step

noncomputable def row400166 : GateEffectSite :=
  effect_400160 0x400166, [0x45, 0x31, 0xc9], 3, 0, 2, Img.Fn.f_400160.b0, 5,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400166 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400166 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400166 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400166) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400169 :=
  step_of_row row400166 (next := 0x400169) (fun _ => rfl) m active atPC step

noncomputable def row400169 : GateEffectSite :=
  effect_400160 0x400169, [0xb8, 0x01, 0x00, 0x00, 0x00], 5, 0, 3, Img.Fn.f_400160.b0, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400169 0xb8 (by decide +kernel) 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400169 0xb8 (by decide +kernel) 0x1) tsc pf))

theorem step400169 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400169) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40016e :=
  step_of_row row400169 (next := 0x40016e) (fun _ => rfl) m active atPC step

noncomputable def row400220 : GateEffectSite :=
  effect_400220 0x400220, [0x31, 0xf6], 2, 0, 0, Img.Fn.f_400220.b0, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400220 0xf6 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400220 0xf6 (by decide +kernel)) tsc pf))

theorem step400220 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400220) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400222 :=
  step_of_row row400220 (next := 0x400222) (fun _ => rfl) m active atPC step

noncomputable def row400222 : GateEffectSite :=
  effect_400220 0x400222, [0x31, 0xd2], 2, 0, 1, Img.Fn.f_400220.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400222 0xd2 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400222 0xd2 (by decide +kernel)) tsc pf))

theorem step400222 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400222) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400224 :=
  step_of_row row400222 (next := 0x400224) (fun _ => rfl) m active atPC step

noncomputable def row400224 : GateEffectSite :=
  effect_400220 0x400224, [0x45, 0x31, 0xd2], 3, 0, 2, Img.Fn.f_400220.b0, 5,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400224 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400224 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400224 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400224) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400227 :=
  step_of_row row400224 (next := 0x400227) (fun _ => rfl) m active atPC step

noncomputable def row400227 : GateEffectSite :=
  effect_400220 0x400227, [0x45, 0x31, 0xc0], 3, 0, 3, Img.Fn.f_400220.b0, 7,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400227 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x400227 0x45 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400227 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400227) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40022a :=
  step_of_row row400227 (next := 0x40022a) (fun _ => rfl) m active atPC step

noncomputable def row40022a : GateEffectSite :=
  effect_400220 0x40022a, [0x45, 0x31, 0xc9], 3, 0, 4, Img.Fn.f_400220.b0, 9,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40022a 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x40022a 0x45 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40022a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40022a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40022d :=
  step_of_row row40022a (next := 0x40022d) (fun _ => rfl) m active atPC step

noncomputable def row40022d : GateEffectSite :=
  effect_400220 0x40022d, [0xb8, 0x03, 0x00, 0x00, 0x00], 5, 0, 5, Img.Fn.f_400220.b0, 11,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40022d 0xb8 (by decide +kernel) 0x3) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40022d 0xb8 (by decide +kernel) 0x3) tsc pf))

theorem step40022d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40022d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400232 :=
  step_of_row row40022d (next := 0x400232) (fun _ => rfl) m active atPC step

noncomputable def row400da8 : GateEffectSite :=
  effect_400980 0x400da8, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 81, 220, Img.Fn.f_400980.b81, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400da8 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400da8 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

theorem step400da8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400da8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400daf :=
  step_of_row row400da8 (next := 0x400daf) (fun _ => rfl) m active atPC step

noncomputable def row400daf : GateEffectSite :=
  effect_400980 0x400daf, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 81, 221, Img.Fn.f_400980.b81, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400daf 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400daf 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

theorem step400daf {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400daf) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400db6 :=
  step_of_row row400daf (next := 0x400db6) (fun _ => rfl) m active atPC step

noncomputable def row400db6 : GateEffectSite :=
  effect_400980 0x400db6, [0xba, 0x03, 0x00, 0x00, 0x00], 5, 81, 222, Img.Fn.f_400980.b81, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400db6 0xba (by decide +kernel) 0x3) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400db6 0xba (by decide +kernel) 0x3) tsc pf))

theorem step400db6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400db6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dbb :=
  step_of_row row400db6 (next := 0x400dbb) (fun _ => rfl) m active atPC step

noncomputable def row400dbb : GateEffectSite :=
  effect_400980 0x400dbb, [0x4c, 0x89, 0xf1], 3, 81, 223, Img.Fn.f_400980.b81, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400dbb 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400dbb 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400dbb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dbb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dbe :=
  step_of_row row400dbb (next := 0x400dbe) (fun _ => rfl) m active atPC step

noncomputable def row400dc3 : GateEffectSite :=
  effect_400980 0x400dc3, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 82, 225, Img.Fn.f_400980.b82, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x400dc3 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x400dc3 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400dc3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dc3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dc8 :=
  step_of_row row400dc3 (next := 0x400dc8) (fun _ => rfl) m active atPC step

noncomputable def row400dca : GateEffectSite :=
  effect_400980 0x400dca, [0x4c, 0x89, 0xf2], 3, 83, 227, Img.Fn.f_400980.b83, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400dca 0x4c 0xf2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400dca 0x4c 0xf2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400dca {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dca) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dcd :=
  step_of_row row400dca (next := 0x400dcd) (fun _ => rfl) m active atPC step

noncomputable def row400dcd : GateEffectSite :=
  effect_400980 0x400dcd, [0x48, 0xc7, 0xc1, 0xc0, 0x10, 0x45, 0x00], 7, 83, 228, Img.Fn.f_400980.b83, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400dcd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400dcd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

theorem step400dcd {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dcd) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dd4 :=
  step_of_row row400dcd (next := 0x400dd4) (fun _ => rfl) m active atPC step

noncomputable def row400dd4 : GateEffectSite :=
  effect_400980 0x400dd4, [0x48, 0x83, 0xe2, 0x07], 4, 83, 229, Img.Fn.f_400980.b83, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x400dd4 0x48 0xe2 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x400dd4 0x48 0xe2 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400dd4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dd4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dd8 :=
  step_of_row row400dd4 (next := 0x400dd8) (fun _ => rfl) m active atPC step

noncomputable def row400dda : GateEffectSite :=
  effect_400980 0x400dda, [0xc6, 0x01, 0x00], 3, 84, 231, Img.Fn.f_400980.b84, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400dda (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400dda (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400dda {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dda) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400ddd :=
  step_of_row row400dda (next := 0x400ddd) (fun _ => rfl) m active atPC step

noncomputable def row400ddd : GateEffectSite :=
  effect_400980 0x400ddd, [0x48, 0xff, 0xc1], 3, 84, 232, Img.Fn.f_400980.b84, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x400ddd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x400ddd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400ddd {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400ddd) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400de0 :=
  step_of_row row400ddd (next := 0x400de0) (fun _ => rfl) m active atPC step

noncomputable def row400de0 : GateEffectSite :=
  effect_400980 0x400de0, [0x48, 0xff, 0xca], 3, 84, 233, Img.Fn.f_400980.b84, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x400de0 0x48 0xca (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x400de0 0x48 0xca (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400de0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400de0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400de3 :=
  step_of_row row400de0 (next := 0x400de3) (fun _ => rfl) m active atPC step

noncomputable def row400de5 : GateEffectSite :=
  effect_400980 0x400de5, [0x41, 0x83, 0xfe, 0x08], 4, 85, 235, Img.Fn.f_400980.b85, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400de5 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400de5 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400de5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400de5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400de9 :=
  step_of_row row400de5 (next := 0x400de9) (fun _ => rfl) m active atPC step

noncomputable def row400deb : GateEffectSite :=
  effect_400980 0x400deb, [0x49, 0x8d, 0x96, 0xc0, 0x10, 0x45, 0x00], 7, 86, 237, Img.Fn.f_400980.b86, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400deb 0x49 (by decide +kernel) 2 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400deb 0x49 (by decide +kernel) 2 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400deb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400deb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400df2 :=
  step_of_row row400deb (next := 0x400df2) (fun _ => rfl) m active atPC step

noncomputable def row400df2 : GateEffectSite :=
  effect_400980 0x400df2, [0xc6, 0x01, 0x00], 3, 87, 238, Img.Fn.f_400980.b87, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400df2 (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400df2 (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400df2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400df2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400df5 :=
  step_of_row row400df2 (next := 0x400df5) (fun _ => rfl) m active atPC step

noncomputable def row400df5 : GateEffectSite :=
  effect_400980 0x400df5, [0xc6, 0x41, 0x01, 0x00], 4, 87, 239, Img.Fn.f_400980.b87, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400df5 (.base 1 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400df5 (.base 1 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400df5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400df5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400df9 :=
  step_of_row row400df5 (next := 0x400df9) (fun _ => rfl) m active atPC step

noncomputable def row400df9 : GateEffectSite :=
  effect_400980 0x400df9, [0xc6, 0x41, 0x02, 0x00], 4, 87, 240, Img.Fn.f_400980.b87, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400df9 (.base 1 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400df9 (.base 1 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400df9 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400df9) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400dfd :=
  step_of_row row400df9 (next := 0x400dfd) (fun _ => rfl) m active atPC step

noncomputable def row400dfd : GateEffectSite :=
  effect_400980 0x400dfd, [0xc6, 0x41, 0x03, 0x00], 4, 87, 241, Img.Fn.f_400980.b87, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400dfd (.base 1 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400dfd (.base 1 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400dfd {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400dfd) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e01 :=
  step_of_row row400dfd (next := 0x400e01) (fun _ => rfl) m active atPC step

noncomputable def row400e01 : GateEffectSite :=
  effect_400980 0x400e01, [0xc6, 0x41, 0x04, 0x00], 4, 87, 242, Img.Fn.f_400980.b87, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e01 (.base 1 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e01 (.base 1 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400e01 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e01) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e05 :=
  step_of_row row400e01 (next := 0x400e05) (fun _ => rfl) m active atPC step

noncomputable def row400e05 : GateEffectSite :=
  effect_400980 0x400e05, [0xc6, 0x41, 0x05, 0x00], 4, 87, 243, Img.Fn.f_400980.b87, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e05 (.base 1 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e05 (.base 1 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400e05 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e05) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e09 :=
  step_of_row row400e05 (next := 0x400e09) (fun _ => rfl) m active atPC step

noncomputable def row400e09 : GateEffectSite :=
  effect_400980 0x400e09, [0xc6, 0x41, 0x06, 0x00], 4, 87, 244, Img.Fn.f_400980.b87, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e09 (.base 1 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e09 (.base 1 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400e09 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e09) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e0d :=
  step_of_row row400e09 (next := 0x400e0d) (fun _ => rfl) m active atPC step

noncomputable def row400e0d : GateEffectSite :=
  effect_400980 0x400e0d, [0xc6, 0x41, 0x07, 0x00], 4, 87, 245, Img.Fn.f_400980.b87, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e0d (.base 1 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e0d (.base 1 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step400e0d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e0d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e11 :=
  step_of_row row400e0d (next := 0x400e11) (fun _ => rfl) m active atPC step

noncomputable def row400e11 : GateEffectSite :=
  effect_400980 0x400e11, [0x48, 0x83, 0xc1, 0x08], 4, 87, 246, Img.Fn.f_400980.b87, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x400e11 0x48 0xc1 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x400e11 0x48 0xc1 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400e11 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e11) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e15 :=
  step_of_row row400e11 (next := 0x400e15) (fun _ => rfl) m active atPC step

noncomputable def row400e15 : GateEffectSite :=
  effect_400980 0x400e15, [0x48, 0x39, 0xd1], 3, 87, 247, Img.Fn.f_400980.b87, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x400e15 0x48 0xd1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x400e15 0x48 0xd1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400e15 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e15) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e18 :=
  step_of_row row400e15 (next := 0x400e18) (fun _ => rfl) m active atPC step

noncomputable def row400e1a : GateEffectSite :=
  effect_400980 0x400e1a, [0x48, 0x85, 0xc0], 3, 88, 249, Img.Fn.f_400980.b88, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400e1a 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400e1a 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400e1a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e1a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e1d :=
  step_of_row row400e1a (next := 0x400e1d) (fun _ => rfl) m active atPC step

noncomputable def row400e23 : GateEffectSite :=
  effect_400980 0x400e23, [0x80, 0x3d, 0xb6, 0x02, 0x15, 0x00, 0x03], 7, 89, 251, Img.Fn.f_400980.b89, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data 0x400e23 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x3)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data 0x400e23 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x3)) tsc pf))

theorem step400e23 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e23) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e2a :=
  step_of_row row400e23 (next := 0x400e2a) (fun _ => rfl) m active atPC step

noncomputable def row40108a : GateEffectSite :=
  effect_400980 0x40108a, [0x48, 0xc7, 0xc0, 0xe1, 0x10, 0x55, 0x00], 7, 130, 385, Img.Fn.f_400980.b130, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x40108a 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x40108a 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

theorem step40108a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40108a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401091 :=
  step_of_row row40108a (next := 0x401091) (fun _ => rfl) m active atPC step

noncomputable def row401091 : GateEffectSite :=
  effect_400980 0x401091, [0xc6, 0x00, 0x00], 3, 131, 386, Img.Fn.f_400980.b131, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401091 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401091 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401091 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401091) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401094 :=
  step_of_row row401091 (next := 0x401094) (fun _ => rfl) m active atPC step

noncomputable def row401094 : GateEffectSite :=
  effect_400980 0x401094, [0xc6, 0x40, 0x01, 0x00], 4, 131, 387, Img.Fn.f_400980.b131, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401094 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401094 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401094 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401094) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401098 :=
  step_of_row row401094 (next := 0x401098) (fun _ => rfl) m active atPC step

noncomputable def row401098 : GateEffectSite :=
  effect_400980 0x401098, [0xc6, 0x40, 0x02, 0x00], 4, 131, 388, Img.Fn.f_400980.b131, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401098 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401098 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401098 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401098) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40109c :=
  step_of_row row401098 (next := 0x40109c) (fun _ => rfl) m active atPC step

noncomputable def row40109c : GateEffectSite :=
  effect_400980 0x40109c, [0xc6, 0x40, 0x03, 0x00], 4, 131, 389, Img.Fn.f_400980.b131, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40109c (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40109c (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40109c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40109c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010a0 :=
  step_of_row row40109c (next := 0x4010a0) (fun _ => rfl) m active atPC step

noncomputable def row4010a0 : GateEffectSite :=
  effect_400980 0x4010a0, [0xc6, 0x40, 0x04, 0x00], 4, 131, 390, Img.Fn.f_400980.b131, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010a0 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010a0 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010a0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010a0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010a4 :=
  step_of_row row4010a0 (next := 0x4010a4) (fun _ => rfl) m active atPC step

noncomputable def row4010a4 : GateEffectSite :=
  effect_400980 0x4010a4, [0xc6, 0x40, 0x05, 0x00], 4, 131, 391, Img.Fn.f_400980.b131, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010a4 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010a4 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010a4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010a4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010a8 :=
  step_of_row row4010a4 (next := 0x4010a8) (fun _ => rfl) m active atPC step

noncomputable def row4010a8 : GateEffectSite :=
  effect_400980 0x4010a8, [0xc6, 0x40, 0x06, 0x00], 4, 131, 392, Img.Fn.f_400980.b131, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010a8 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010a8 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010a8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010a8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010ac :=
  step_of_row row4010a8 (next := 0x4010ac) (fun _ => rfl) m active atPC step

noncomputable def row4010ac : GateEffectSite :=
  effect_400980 0x4010ac, [0xc6, 0x40, 0x07, 0x00], 4, 131, 393, Img.Fn.f_400980.b131, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010ac (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010ac (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010ac {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010ac) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010b0 :=
  step_of_row row4010ac (next := 0x4010b0) (fun _ => rfl) m active atPC step

noncomputable def row4010b0 : GateEffectSite :=
  effect_400980 0x4010b0, [0xc6, 0x40, 0x08, 0x00], 4, 131, 394, Img.Fn.f_400980.b131, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010b0 (.base 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010b0 (.base 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010b0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010b0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010b4 :=
  step_of_row row4010b0 (next := 0x4010b4) (fun _ => rfl) m active atPC step

noncomputable def row4010b4 : GateEffectSite :=
  effect_400980 0x4010b4, [0xc6, 0x40, 0x09, 0x00], 4, 131, 395, Img.Fn.f_400980.b131, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010b4 (.base 0 (.d8 0x9)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010b4 (.base 0 (.d8 0x9)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010b4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010b4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010b8 :=
  step_of_row row4010b4 (next := 0x4010b8) (fun _ => rfl) m active atPC step

noncomputable def row4010b8 : GateEffectSite :=
  effect_400980 0x4010b8, [0xc6, 0x40, 0x0a, 0x00], 4, 131, 396, Img.Fn.f_400980.b131, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010b8 (.base 0 (.d8 0xa)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010b8 (.base 0 (.d8 0xa)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010b8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010b8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010bc :=
  step_of_row row4010b8 (next := 0x4010bc) (fun _ => rfl) m active atPC step

noncomputable def row4010bc : GateEffectSite :=
  effect_400980 0x4010bc, [0xc6, 0x40, 0x0b, 0x00], 4, 131, 397, Img.Fn.f_400980.b131, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010bc (.base 0 (.d8 0xb)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010bc (.base 0 (.d8 0xb)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010bc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010bc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010c0 :=
  step_of_row row4010bc (next := 0x4010c0) (fun _ => rfl) m active atPC step

noncomputable def row4010c0 : GateEffectSite :=
  effect_400980 0x4010c0, [0xc6, 0x40, 0x0c, 0x00], 4, 131, 398, Img.Fn.f_400980.b131, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010c0 (.base 0 (.d8 0xc)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010c0 (.base 0 (.d8 0xc)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010c0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010c0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010c4 :=
  step_of_row row4010c0 (next := 0x4010c4) (fun _ => rfl) m active atPC step

noncomputable def row4010c4 : GateEffectSite :=
  effect_400980 0x4010c4, [0xc6, 0x40, 0x0d, 0x00], 4, 131, 399, Img.Fn.f_400980.b131, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010c4 (.base 0 (.d8 0xd)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010c4 (.base 0 (.d8 0xd)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010c4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010c4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010c8 :=
  step_of_row row4010c4 (next := 0x4010c8) (fun _ => rfl) m active atPC step

noncomputable def row4010c8 : GateEffectSite :=
  effect_400980 0x4010c8, [0xc6, 0x40, 0x0e, 0x00], 4, 131, 400, Img.Fn.f_400980.b131, 14,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010c8 (.base 0 (.d8 0xe)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010c8 (.base 0 (.d8 0xe)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010c8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010c8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010cc :=
  step_of_row row4010c8 (next := 0x4010cc) (fun _ => rfl) m active atPC step

noncomputable def row4010cc : GateEffectSite :=
  effect_400980 0x4010cc, [0xc6, 0x40, 0x0f, 0x00], 4, 131, 401, Img.Fn.f_400980.b131, 15,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010cc (.base 0 (.d8 0xf)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010cc (.base 0 (.d8 0xf)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010cc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010cc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010d0 :=
  step_of_row row4010cc (next := 0x4010d0) (fun _ => rfl) m active atPC step

noncomputable def row4010d0 : GateEffectSite :=
  effect_400980 0x4010d0, [0xc6, 0x40, 0x10, 0x00], 4, 131, 402, Img.Fn.f_400980.b131, 16,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010d0 (.base 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010d0 (.base 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010d0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010d0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010d4 :=
  step_of_row row4010d0 (next := 0x4010d4) (fun _ => rfl) m active atPC step

noncomputable def row4010d4 : GateEffectSite :=
  effect_400980 0x4010d4, [0xc6, 0x40, 0x11, 0x00], 4, 131, 403, Img.Fn.f_400980.b131, 17,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010d4 (.base 0 (.d8 0x11)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010d4 (.base 0 (.d8 0x11)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010d4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010d4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010d8 :=
  step_of_row row4010d4 (next := 0x4010d8) (fun _ => rfl) m active atPC step

noncomputable def row4010d8 : GateEffectSite :=
  effect_400980 0x4010d8, [0xc6, 0x40, 0x12, 0x00], 4, 131, 404, Img.Fn.f_400980.b131, 18,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010d8 (.base 0 (.d8 0x12)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010d8 (.base 0 (.d8 0x12)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010d8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010d8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010dc :=
  step_of_row row4010d8 (next := 0x4010dc) (fun _ => rfl) m active atPC step

noncomputable def row4010dc : GateEffectSite :=
  effect_400980 0x4010dc, [0x48, 0x83, 0xc0, 0x13], 4, 131, 405, Img.Fn.f_400980.b131, 20,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4010dc 0x48 0xc0 0x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4010dc 0x48 0xc0 0x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4010dc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010dc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010e0 :=
  step_of_row row4010dc (next := 0x4010e0) (fun _ => rfl) m active atPC step

noncomputable def row4010e0 : GateEffectSite :=
  effect_400980 0x4010e0, [0x48, 0x3d, 0x22, 0x47, 0x55, 0x00], 6, 131, 406, Img.Fn.f_400980.b131, 22,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x4010e0 0x48 0x554722 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x4010e0 0x48 0x554722 (by decide +kernel)) tsc pf))

theorem step4010e0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010e0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010e6 :=
  step_of_row row4010e0 (next := 0x4010e6) (fun _ => rfl) m active atPC step

noncomputable def row4010e8 : GateEffectSite :=
  effect_400980 0x4010e8, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 132, 408, Img.Fn.f_400980.b132, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x4010e8 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x4010e8 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010e8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010e8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010ed :=
  step_of_row row4010e8 (next := 0x4010ed) (fun _ => rfl) m active atPC step

noncomputable def row4010ef : GateEffectSite :=
  effect_400980 0x4010ef, [0x4c, 0x89, 0xf1], 3, 133, 410, Img.Fn.f_400980.b133, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4010ef 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4010ef 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4010ef {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010ef) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010f2 :=
  step_of_row row4010ef (next := 0x4010f2) (fun _ => rfl) m active atPC step

noncomputable def row4010f2 : GateEffectSite :=
  effect_400980 0x4010f2, [0x48, 0xc7, 0xc0, 0xc0, 0x10, 0x45, 0x00], 7, 133, 411, Img.Fn.f_400980.b133, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4010f2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4010f2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

theorem step4010f2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010f2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010f9 :=
  step_of_row row4010f2 (next := 0x4010f9) (fun _ => rfl) m active atPC step

noncomputable def row4010f9 : GateEffectSite :=
  effect_400980 0x4010f9, [0x48, 0x83, 0xe1, 0x07], 4, 133, 412, Img.Fn.f_400980.b133, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x4010f9 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x4010f9 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4010f9 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010f9) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4010fd :=
  step_of_row row4010f9 (next := 0x4010fd) (fun _ => rfl) m active atPC step

noncomputable def row4010ff : GateEffectSite :=
  effect_400980 0x4010ff, [0xc6, 0x00, 0x00], 3, 134, 414, Img.Fn.f_400980.b134, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010ff (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010ff (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4010ff {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4010ff) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401102 :=
  step_of_row row4010ff (next := 0x401102) (fun _ => rfl) m active atPC step

noncomputable def row401102 : GateEffectSite :=
  effect_400980 0x401102, [0x48, 0xff, 0xc0], 3, 134, 415, Img.Fn.f_400980.b134, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x401102 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x401102 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401102 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401102) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401105 :=
  step_of_row row401102 (next := 0x401105) (fun _ => rfl) m active atPC step

noncomputable def row401105 : GateEffectSite :=
  effect_400980 0x401105, [0x48, 0xff, 0xc9], 3, 134, 416, Img.Fn.f_400980.b134, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x401105 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x401105 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401105 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401105) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401108 :=
  step_of_row row401105 (next := 0x401108) (fun _ => rfl) m active atPC step

noncomputable def row40110a : GateEffectSite :=
  effect_400980 0x40110a, [0x41, 0x83, 0xfe, 0x08], 4, 135, 418, Img.Fn.f_400980.b135, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x40110a 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x40110a 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40110a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40110a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40110e :=
  step_of_row row40110a (next := 0x40110e) (fun _ => rfl) m active atPC step

noncomputable def row401110 : GateEffectSite :=
  effect_400980 0x401110, [0x49, 0x8d, 0x8e, 0xc0, 0x10, 0x45, 0x00], 7, 136, 420, Img.Fn.f_400980.b136, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x401110 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x401110 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401110 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401110) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401117 :=
  step_of_row row401110 (next := 0x401117) (fun _ => rfl) m active atPC step

noncomputable def row401117 : GateEffectSite :=
  effect_400980 0x401117, [0xc6, 0x00, 0x00], 3, 137, 421, Img.Fn.f_400980.b137, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401117 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401117 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401117 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401117) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40111a :=
  step_of_row row401117 (next := 0x40111a) (fun _ => rfl) m active atPC step

noncomputable def row40111a : GateEffectSite :=
  effect_400980 0x40111a, [0xc6, 0x40, 0x01, 0x00], 4, 137, 422, Img.Fn.f_400980.b137, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40111a (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40111a (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40111a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40111a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40111e :=
  step_of_row row40111a (next := 0x40111e) (fun _ => rfl) m active atPC step

noncomputable def row40111e : GateEffectSite :=
  effect_400980 0x40111e, [0xc6, 0x40, 0x02, 0x00], 4, 137, 423, Img.Fn.f_400980.b137, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40111e (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40111e (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40111e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40111e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401122 :=
  step_of_row row40111e (next := 0x401122) (fun _ => rfl) m active atPC step

noncomputable def row401122 : GateEffectSite :=
  effect_400980 0x401122, [0xc6, 0x40, 0x03, 0x00], 4, 137, 424, Img.Fn.f_400980.b137, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401122 (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401122 (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401122 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401122) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401126 :=
  step_of_row row401122 (next := 0x401126) (fun _ => rfl) m active atPC step

noncomputable def row401126 : GateEffectSite :=
  effect_400980 0x401126, [0xc6, 0x40, 0x04, 0x00], 4, 137, 425, Img.Fn.f_400980.b137, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401126 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401126 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401126 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401126) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40112a :=
  step_of_row row401126 (next := 0x40112a) (fun _ => rfl) m active atPC step

noncomputable def row40112a : GateEffectSite :=
  effect_400980 0x40112a, [0xc6, 0x40, 0x05, 0x00], 4, 137, 426, Img.Fn.f_400980.b137, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40112a (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40112a (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40112a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40112a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40112e :=
  step_of_row row40112a (next := 0x40112e) (fun _ => rfl) m active atPC step

noncomputable def row40112e : GateEffectSite :=
  effect_400980 0x40112e, [0xc6, 0x40, 0x06, 0x00], 4, 137, 427, Img.Fn.f_400980.b137, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40112e (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40112e (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40112e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40112e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401132 :=
  step_of_row row40112e (next := 0x401132) (fun _ => rfl) m active atPC step

noncomputable def row401132 : GateEffectSite :=
  effect_400980 0x401132, [0xc6, 0x40, 0x07, 0x00], 4, 137, 428, Img.Fn.f_400980.b137, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401132 (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401132 (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401132 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401132) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401136 :=
  step_of_row row401132 (next := 0x401136) (fun _ => rfl) m active atPC step

noncomputable def row401136 : GateEffectSite :=
  effect_400980 0x401136, [0x48, 0x83, 0xc0, 0x08], 4, 137, 429, Img.Fn.f_400980.b137, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x401136 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x401136 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401136 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401136) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40113a :=
  step_of_row row401136 (next := 0x40113a) (fun _ => rfl) m active atPC step

noncomputable def row40113a : GateEffectSite :=
  effect_400980 0x40113a, [0x48, 0x39, 0xc8], 3, 137, 430, Img.Fn.f_400980.b137, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x40113a 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x40113a 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40113a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40113a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40113d :=
  step_of_row row40113a (next := 0x40113d) (fun _ => rfl) m active atPC step

noncomputable def row40113f : GateEffectSite :=
  effect_400980 0x40113f, [0x4c, 0x8b, 0x3d, 0xca, 0xce, 0x04, 0x00], 7, 138, 432, Img.Fn.f_400980.b138, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x40113f 0x4c (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 54)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x40113f 0x4c (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 54)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step40113f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40113f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401146 :=
  step_of_row row40113f (next := 0x401146) (fun _ => rfl) m active atPC step

noncomputable def row4066d0 : GateEffectSite :=
  effect_4066d0 0x4066d0, [0x49, 0x89, 0xd0], 3, 0, 0, Img.Fn.f_4066d0.b0, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4066d0 0x49 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4066d0 0x49 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066d0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066d0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066d3 :=
  step_of_row row4066d0 (next := 0x4066d3) (fun _ => rfl) m active atPC step

noncomputable def row4066d3 : GateEffectSite :=
  effect_4066d0 0x4066d3, [0x48, 0x89, 0xfa], 3, 0, 1, Img.Fn.f_4066d0.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4066d3 0x48 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4066d3 0x48 0xfa (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066d3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066d3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066d6 :=
  step_of_row row4066d3 (next := 0x4066d6) (fun _ => rfl) m active atPC step

noncomputable def row4066d6 : GateEffectSite :=
  effect_4066d0 0x4066d6, [0x40, 0x0f, 0xb6, 0xce], 4, 0, 2, Img.Fn.f_4066d0.b0, 5,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r8_rex_effect_step 0x4066d6 0x40 (by decide +kernel) 0xce (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r8_rex_effect_exact 0x4066d6 0x40 (by decide +kernel) 0xce (by decide +kernel)) tsc pf))

theorem step4066d6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066d6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066da :=
  step_of_row row4066d6 (next := 0x4066da) (fun _ => rfl) m active atPC step

noncomputable def row4066da : GateEffectSite :=
  effect_4066d0 0x4066da, [0x48, 0xb8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01], 10, 0, 3, Img.Fn.f_4066d0.b0, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x4066da 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x101010101010101) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x4066da 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x101010101010101) tsc pf))

theorem step4066da {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066da) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066e4 :=
  step_of_row row4066da (next := 0x4066e4) (fun _ => rfl) m active atPC step

noncomputable def row4066e4 : GateEffectSite :=
  effect_4066d0 0x4066e4, [0x48, 0x0f, 0xaf, 0xc1], 4, 0, 4, Img.Fn.f_4066d0.b0, 9,
    (fun tsc pf => (StepEffectAt.of_model (imul_r64_r64_effect_step 0x4066e4 0x48 (by decide +kernel) 0xc1 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (imul_r64_r64_effect_exact 0x4066e4 0x48 (by decide +kernel) 0xc1 (by decide +kernel)) tsc pf))

theorem step4066e4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066e4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066e8 :=
  step_of_row row4066e4 (next := 0x4066e8) (fun _ => rfl) m active atPC step

noncomputable def row4066e8 : GateEffectSite :=
  effect_4066d0 0x4066e8, [0x89, 0xd1], 2, 0, 5, Img.Fn.f_4066d0.b0, 11,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step 0x4066e8 0xd1 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact 0x4066e8 0xd1 (by decide +kernel)) tsc pf))

theorem step4066e8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066e8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066ea :=
  step_of_row row4066e8 (next := 0x4066ea) (fun _ => rfl) m active atPC step

noncomputable def row4066ea : GateEffectSite :=
  effect_4066d0 0x4066ea, [0xf7, 0xd9], 2, 0, 6, Img.Fn.f_4066d0.b0, 13,
    (fun tsc pf => (StepEffectAt.of_model (neg_r32_effect_step 0x4066ea 0xd9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (neg_r32_effect_exact 0x4066ea 0xd9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066ea {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066ea) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066ec :=
  step_of_row row4066ea (next := 0x4066ec) (fun _ => rfl) m active atPC step

noncomputable def row4066ec : GateEffectSite :=
  effect_4066d0 0x4066ec, [0x83, 0xe1, 0x07], 3, 0, 7, Img.Fn.f_4066d0.b0, 15,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step 0x4066ec 0xe1 0x7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact 0x4066ec 0xe1 0x7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066ec {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066ec) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066ef :=
  step_of_row row4066ec (next := 0x4066ef) (fun _ => rfl) m active atPC step

noncomputable def row4066ef : GateEffectSite :=
  effect_4066d0 0x4066ef, [0x49, 0x39, 0xc8], 3, 0, 8, Img.Fn.f_4066d0.b0, 17,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4066ef 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4066ef 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066ef {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066ef) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066f2 :=
  step_of_row row4066ef (next := 0x4066f2) (fun _ => rfl) m active atPC step

noncomputable def row4066f2 : GateEffectSite :=
  effect_4066d0 0x4066f2, [0x49, 0x0f, 0x42, 0xc8], 4, 0, 9, Img.Fn.f_4066d0.b0, 19,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x4066f2 2 0x49 (by decide +kernel) 0xc8 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x4066f2 2 0x49 (by decide +kernel) 0xc8 (by decide +kernel) c)) tsc pf))

theorem step4066f2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066f2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066f6 :=
  step_of_row row4066f2 (next := 0x4066f6) (fun _ => rfl) m active atPC step

noncomputable def row4066f6 : GateEffectSite :=
  effect_4066d0 0x4066f6, [0x49, 0x29, 0xc8], 3, 0, 10, Img.Fn.f_4066d0.b0, 21,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x4066f6 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x4066f6 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066f6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066f6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066f9 :=
  step_of_row row4066f6 (next := 0x4066f9) (fun _ => rfl) m active atPC step

noncomputable def row4066f9 : GateEffectSite :=
  effect_4066d0 0x4066f9, [0x4c, 0x89, 0xc6], 3, 0, 11, Img.Fn.f_4066d0.b0, 23,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4066f9 0x4c 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4066f9 0x4c 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066f9 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066f9) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4066fc :=
  step_of_row row4066f9 (next := 0x4066fc) (fun _ => rfl) m active atPC step

noncomputable def row4066fc : GateEffectSite :=
  effect_4066d0 0x4066fc, [0x48, 0xc1, 0xee, 0x03], 4, 0, 12, Img.Fn.f_4066d0.b0, 25,
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x4066fc 0x48 0xee 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x4066fc 0x48 0xee 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4066fc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4066fc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406700 :=
  step_of_row row4066fc (next := 0x406700) (fun _ => rfl) m active atPC step

noncomputable def row406700 : GateEffectSite :=
  effect_4066d0 0x406700, [0x41, 0x83, 0xe0, 0x07], 4, 0, 13, Img.Fn.f_4066d0.b0, 27,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x406700 0x41 0xe0 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x406700 0x41 0xe0 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406700 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406700) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406704 :=
  step_of_row row406700 (next := 0x406704) (fun _ => rfl) m active atPC step

noncomputable def row406706 : GateEffectSite :=
  effect_4066d0 0x406706, [0x48, 0x89, 0xf1], 3, 2, 15, Img.Fn.f_4066d0.b2, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406706 0x48 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406706 0x48 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406706 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406706) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406709 :=
  step_of_row row406706 (next := 0x406709) (fun _ => rfl) m active atPC step

noncomputable def row40670c : GateEffectSite :=
  effect_4066d0 0x40670c, [0x4c, 0x89, 0xc1], 3, 4, 17, Img.Fn.f_4066d0.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40670c 0x4c 0xc1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40670c 0x4c 0xc1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40670c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40670c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40670f :=
  step_of_row row40670c (next := 0x40670f) (fun _ => rfl) m active atPC step

noncomputable def row406711 : GateEffectSite :=
  effect_4066d0 0x406711, [0x48, 0x89, 0xd0], 3, 6, 19, Img.Fn.f_4066d0.b6, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406711 0x48 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406711 0x48 0xd0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406711 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406711) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406714 :=
  step_of_row row406711 (next := 0x406714) (fun _ => rfl) m active atPC step

noncomputable def row406720 : GateEffectSite :=
  effect_406720 0x406720, [0x55], 1, 0, 0, Img.Fn.f_406720.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x406720 0x55 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x406720 0x55 (by decide +kernel))) tsc pf))

theorem step406720 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406720) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406721 :=
  step_of_row row406720 (next := 0x406721) (fun _ => rfl) m active atPC step

noncomputable def row406721 : GateEffectSite :=
  effect_406720 0x406721, [0x48, 0x89, 0xe5], 3, 0, 1, Img.Fn.f_406720.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406721 0x48 0xe5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406721 0x48 0xe5 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406721 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406721) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406724 :=
  step_of_row row406721 (next := 0x406724) (fun _ => rfl) m active atPC step

noncomputable def row406724 : GateEffectSite :=
  effect_406720 0x406724, [0x41, 0x57], 2, 0, 2, Img.Fn.f_406720.b0, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x406724 0x41 0x57 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x406724 0x41 0x57 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step406724 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406724) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406726 :=
  step_of_row row406724 (next := 0x406726) (fun _ => rfl) m active atPC step

noncomputable def row406726 : GateEffectSite :=
  effect_406720 0x406726, [0x41, 0x56], 2, 0, 3, Img.Fn.f_406720.b0, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x406726 0x41 0x56 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x406726 0x41 0x56 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step406726 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406726) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406728 :=
  step_of_row row406726 (next := 0x406728) (fun _ => rfl) m active atPC step

noncomputable def row406728 : GateEffectSite :=
  effect_406720 0x406728, [0x41, 0x54], 2, 0, 4, Img.Fn.f_406720.b0, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x406728 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x406728 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step406728 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406728) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40672a :=
  step_of_row row406728 (next := 0x40672a) (fun _ => rfl) m active atPC step

noncomputable def row40672a : GateEffectSite :=
  effect_406720 0x40672a, [0x53], 1, 0, 5, Img.Fn.f_406720.b0, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x40672a 0x53 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x40672a 0x53 (by decide +kernel))) tsc pf))

theorem step40672a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40672a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40672b :=
  step_of_row row40672a (next := 0x40672b) (fun _ => rfl) m active atPC step

noncomputable def row40672b : GateEffectSite :=
  effect_406720 0x40672b, [0x48, 0x83, 0xec, 0x10], 4, 0, 6, Img.Fn.f_406720.b0, 13,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step 0x40672b 0x48 0xec 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact 0x40672b 0x48 0xec 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40672b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40672b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40672f :=
  step_of_row row40672b (next := 0x40672f) (fun _ => rfl) m active atPC step

noncomputable def row40672f : GateEffectSite :=
  effect_406720 0x40672f, [0x48, 0x89, 0xd1], 3, 0, 7, Img.Fn.f_406720.b0, 15,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40672f 0x48 0xd1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40672f 0x48 0xd1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40672f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40672f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406732 :=
  step_of_row row40672f (next := 0x406732) (fun _ => rfl) m active atPC step

noncomputable def row406732 : GateEffectSite :=
  effect_406720 0x406732, [0x48, 0x89, 0xf2], 3, 0, 8, Img.Fn.f_406720.b0, 17,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406732 0x48 0xf2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406732 0x48 0xf2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406732 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406732) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406735 :=
  step_of_row row406732 (next := 0x406735) (fun _ => rfl) m active atPC step

noncomputable def row406735 : GateEffectSite :=
  effect_406720 0x406735, [0x48, 0x89, 0xfe], 3, 0, 9, Img.Fn.f_406720.b0, 19,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406735 0x48 0xfe (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406735 0x48 0xfe (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406735 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406735) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406738 :=
  step_of_row row406735 (next := 0x406738) (fun _ => rfl) m active atPC step

noncomputable def row406738 : GateEffectSite :=
  effect_406720 0x406738, [0x49, 0x89, 0xc8], 3, 0, 10, Img.Fn.f_406720.b0, 21,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406738 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406738 0x49 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406738 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406738) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40673b :=
  step_of_row row406738 (next := 0x40673b) (fun _ => rfl) m active atPC step

noncomputable def row40673b : GateEffectSite :=
  effect_406720 0x40673b, [0x49, 0x83, 0xe0, 0xf0], 4, 0, 11, Img.Fn.f_406720.b0, 24,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x40673b 0x49 0xe0 0xf0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x40673b 0x49 0xe0 0xf0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40673b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40673b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40673f :=
  step_of_row row40673b (next := 0x40673f) (fun _ => rfl) m active atPC step

noncomputable def row406741 : GateEffectSite :=
  effect_406720 0x406741, [0x4e, 0x8d, 0x0c, 0x06], 4, 1, 13, Img.Fn.f_406720.b1, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x406741 0x4e (by decide +kernel) 1 (.sib 6 (some 8) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x406741 0x4e (by decide +kernel) 1 (.sib 6 (some 8) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406741 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406741) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406745 :=
  step_of_row row406741 (next := 0x406745) (fun _ => rfl) m active atPC step

noncomputable def row406745 : GateEffectSite :=
  effect_406720 0x406745, [0x4e, 0x8d, 0x14, 0x02], 4, 1, 14, Img.Fn.f_406720.b1, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x406745 0x4e (by decide +kernel) 2 (.sib 2 (some 8) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x406745 0x4e (by decide +kernel) 2 (.sib 2 (some 8) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406745 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406745) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406749 :=
  step_of_row row406745 (next := 0x406749) (fun _ => rfl) m active atPC step

noncomputable def row406749 : GateEffectSite :=
  effect_406720 0x406749, [0x45, 0x31, 0xdb], 3, 1, 15, Img.Fn.f_406720.b1, 5,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x406749 0x45 0xdb (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x406749 0x45 0xdb (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406749 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406749) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40674c :=
  step_of_row row406749 (next := 0x40674c) (fun _ => rfl) m active atPC step

noncomputable def row40674c : GateEffectSite :=
  effect_406720 0x40674c, [0x0f, 0x1f, 0x40, 0x00], 4, 1, 16, Img.Fn.f_406720.b1, 6,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x40674c [] (by decide +kernel) (by decide +kernel) (.base 0 (.d8 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x40674c [] (by decide +kernel) (by decide +kernel) (.base 0 (.d8 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40674c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40674c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406750 :=
  step_of_row row40674c (next := 0x406750) (fun _ => rfl) m active atPC step

noncomputable def row406750 : GateEffectSite :=
  effect_406720 0x406750, [0x4a, 0x8b, 0x04, 0x1e], 4, 2, 17, Img.Fn.f_406720.b2, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x406750 0x4a (by decide +kernel) 0 (.sib 6 (some 11) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x406750 0x4a (by decide +kernel) 0 (.sib 6 (some 11) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step406750 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406750) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406754 :=
  step_of_row row406750 (next := 0x406754) (fun _ => rfl) m active atPC step

noncomputable def row406754 : GateEffectSite :=
  effect_406720 0x406754, [0x4a, 0x8b, 0x5c, 0x1e, 0x08], 5, 2, 18, Img.Fn.f_406720.b2, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x406754 0x4a (by decide +kernel) 3 (.sib 6 (some 11) 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x406754 0x4a (by decide +kernel) 3 (.sib 6 (some 11) 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step406754 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406754) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406759 :=
  step_of_row row406754 (next := 0x406759) (fun _ => rfl) m active atPC step

noncomputable def row406759 : GateEffectSite :=
  effect_406720 0x406759, [0x4a, 0x8b, 0x3c, 0x1a], 4, 2, 19, Img.Fn.f_406720.b2, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x406759 0x4a (by decide +kernel) 7 (.sib 2 (some 11) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x406759 0x4a (by decide +kernel) 7 (.sib 2 (some 11) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step406759 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406759) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40675d :=
  step_of_row row406759 (next := 0x40675d) (fun _ => rfl) m active atPC step

noncomputable def row40675d : GateEffectSite :=
  effect_406720 0x40675d, [0x4e, 0x8b, 0x74, 0x1a, 0x08], 5, 2, 20, Img.Fn.f_406720.b2, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x40675d 0x4e (by decide +kernel) 6 (.sib 2 (some 11) 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x40675d 0x4e (by decide +kernel) 6 (.sib 2 (some 11) 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step40675d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40675d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406762 :=
  step_of_row row40675d (next := 0x406762) (fun _ => rfl) m active atPC step

noncomputable def row406762 : GateEffectSite :=
  effect_406720 0x406762, [0x49, 0x89, 0xdf], 3, 2, 21, Img.Fn.f_406720.b2, 9,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406762 0x49 0xdf (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406762 0x49 0xdf (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406762 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406762) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406765 :=
  step_of_row row406762 (next := 0x406765) (fun _ => rfl) m active atPC step

noncomputable def row406765 : GateEffectSite :=
  effect_406720 0x406765, [0x4d, 0x31, 0xf7], 3, 2, 22, Img.Fn.f_406720.b2, 11,
    (fun tsc pf => (StepEffectAt.of_model (xor_r64_r64_effect_step 0x406765 0x4d 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r64_r64_effect_exact 0x406765 0x4d 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406765 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406765) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406768 :=
  step_of_row row406765 (next := 0x406768) (fun _ => rfl) m active atPC step

noncomputable def row406768 : GateEffectSite :=
  effect_406720 0x406768, [0x49, 0x89, 0xc4], 3, 2, 23, Img.Fn.f_406720.b2, 13,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406768 0x49 0xc4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406768 0x49 0xc4 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406768 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406768) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40676b :=
  step_of_row row406768 (next := 0x40676b) (fun _ => rfl) m active atPC step

noncomputable def row40676b : GateEffectSite :=
  effect_406720 0x40676b, [0x49, 0x31, 0xfc], 3, 2, 24, Img.Fn.f_406720.b2, 15,
    (fun tsc pf => (StepEffectAt.of_model (xor_r64_r64_effect_step 0x40676b 0x49 0xfc (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r64_r64_effect_exact 0x40676b 0x49 0xfc (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40676b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40676b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40676e :=
  step_of_row row40676b (next := 0x40676e) (fun _ => rfl) m active atPC step

noncomputable def row40676e : GateEffectSite :=
  effect_406720 0x40676e, [0x4d, 0x09, 0xfc], 3, 2, 25, Img.Fn.f_406720.b2, 18,
    (fun tsc pf => (StepEffectAt.of_model (or_r64_r64_effect_step 0x40676e 0x4d 0xfc (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (or_r64_r64_effect_exact 0x40676e 0x4d 0xfc (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40676e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40676e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406771 :=
  step_of_row row40676e (next := 0x406771) (fun _ => rfl) m active atPC step

noncomputable def row406773 : GateEffectSite :=
  effect_406720 0x406773, [0x49, 0x83, 0xc3, 0x10], 4, 3, 27, Img.Fn.f_406720.b3, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x406773 0x49 0xc3 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x406773 0x49 0xc3 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406773 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406773) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406777 :=
  step_of_row row406773 (next := 0x406777) (fun _ => rfl) m active atPC step

noncomputable def row406777 : GateEffectSite :=
  effect_406720 0x406777, [0x4d, 0x39, 0xd8], 3, 3, 28, Img.Fn.f_406720.b3, 3,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x406777 0x4d 0xd8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x406777 0x4d 0xd8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406777 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406777) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40677a :=
  step_of_row row406777 (next := 0x40677a) (fun _ => rfl) m active atPC step

noncomputable def row40677c : GateEffectSite :=
  effect_406720 0x40677c, [0x4c, 0x89, 0xd2], 3, 4, 30, Img.Fn.f_406720.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40677c 0x4c 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40677c 0x4c 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40677c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40677c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40677f :=
  step_of_row row40677c (next := 0x40677f) (fun _ => rfl) m active atPC step

noncomputable def row40677f : GateEffectSite :=
  effect_406720 0x40677f, [0x4c, 0x89, 0xce], 3, 4, 31, Img.Fn.f_406720.b4, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40677f 0x4c 0xce (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40677f 0x4c 0xce (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40677f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40677f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406782 :=
  step_of_row row40677f (next := 0x406782) (fun _ => rfl) m active atPC step

noncomputable def row406782 : GateEffectSite :=
  effect_406720 0x406782, [0x83, 0xe1, 0x0f], 3, 5, 32, Img.Fn.f_406720.b5, 1,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_effect_step 0x406782 0xe1 0xf (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_effect_exact 0x406782 0xe1 0xf (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406782 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406782) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406785 :=
  step_of_row row406782 (next := 0x406785) (fun _ => rfl) m active atPC step

noncomputable def row406785 : GateEffectSite :=
  effect_406720 0x406785, [0x48, 0x8d, 0x7d, 0xd8], 4, 5, 33, Img.Fn.f_406720.b5, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x406785 0x48 (by decide +kernel) 7 (.base 5 (.d8 0xd8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x406785 0x48 (by decide +kernel) 7 (.base 5 (.d8 0xd8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406785 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406785) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406789 :=
  step_of_row row406785 (next := 0x406789) (fun _ => rfl) m active atPC step

noncomputable def row406790 : GateEffectSite :=
  effect_406720 0x406790, [0x48, 0x39, 0xf8], 3, 7, 36, Img.Fn.f_406720.b7, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x406790 0x48 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x406790 0x48 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406790 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406790) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406793 :=
  step_of_row row406790 (next := 0x406793) (fun _ => rfl) m active atPC step

noncomputable def row406795 : GateEffectSite :=
  effect_406720 0x406795, [0x4c, 0x39, 0xf3], 3, 8, 38, Img.Fn.f_406720.b8, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x406795 0x4c 0xf3 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x406795 0x4c 0xf3 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406795 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406795) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406798 :=
  step_of_row row406795 (next := 0x406798) (fun _ => rfl) m active atPC step

noncomputable def row40679a : GateEffectSite :=
  effect_406720 0x40679a, [0x48, 0x89, 0xd8], 3, 9, 40, Img.Fn.f_406720.b9, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40679a 0x48 0xd8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40679a 0x48 0xd8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40679a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40679a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40679d :=
  step_of_row row40679a (next := 0x40679d) (fun _ => rfl) m active atPC step

noncomputable def row40679d : GateEffectSite :=
  effect_406720 0x40679d, [0x4c, 0x89, 0xf7], 3, 9, 41, Img.Fn.f_406720.b9, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40679d 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40679d 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40679d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40679d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067a0 :=
  step_of_row row40679d (next := 0x4067a0) (fun _ => rfl) m active atPC step

noncomputable def row4067a0 : GateEffectSite :=
  effect_406720 0x4067a0, [0x39, 0xf8], 2, 10, 42, Img.Fn.f_406720.b10, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step 0x4067a0 0xf8 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact 0x4067a0 0xf8 (by decide +kernel)) tsc pf))

theorem step4067a0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067a0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067a2 :=
  step_of_row row4067a0 (next := 0x4067a2) (fun _ => rfl) m active atPC step

noncomputable def row4067a4 : GateEffectSite :=
  effect_406720 0x4067a4, [0x48, 0xc1, 0xef, 0x20], 4, 11, 44, Img.Fn.f_406720.b11, 1,
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x4067a4 0x48 0xef 0x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x4067a4 0x48 0xef 0x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067a4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067a4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067a8 :=
  step_of_row row4067a4 (next := 0x4067a8) (fun _ => rfl) m active atPC step

noncomputable def row4067a8 : GateEffectSite :=
  effect_406720 0x4067a8, [0x48, 0xc1, 0xe8, 0x20], 4, 11, 45, Img.Fn.f_406720.b11, 3,
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x4067a8 0x48 0xe8 0x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x4067a8 0x48 0xe8 0x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067a8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067a8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067ac :=
  step_of_row row4067a8 (next := 0x4067ac) (fun _ => rfl) m active atPC step

noncomputable def row4067ac : GateEffectSite :=
  effect_406720 0x4067ac, [0x48, 0x39, 0xf8], 3, 11, 46, Img.Fn.f_406720.b11, 5,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4067ac 0x48 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4067ac 0x48 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067ac {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067ac) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067af :=
  step_of_row row4067ac (next := 0x4067af) (fun _ => rfl) m active atPC step

noncomputable def row4067b1 : GateEffectSite :=
  effect_406720 0x4067b1, [0x66, 0x39, 0xf8], 3, 12, 48, Img.Fn.f_406720.b12, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r16_r16_effect_step 0x4067b1 0xf8 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r16_r16_effect_exact 0x4067b1 0xf8 (by decide +kernel)) tsc pf))

theorem step4067b1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067b1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067b4 :=
  step_of_row row4067b1 (next := 0x4067b4) (fun _ => rfl) m active atPC step

noncomputable def row4067b6 : GateEffectSite :=
  effect_406720 0x4067b6, [0xc1, 0xef, 0x10], 3, 13, 50, Img.Fn.f_406720.b13, 1,
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step 0x4067b6 0xef 0x10 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact 0x4067b6 0xef 0x10 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067b6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067b6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067b9 :=
  step_of_row row4067b6 (next := 0x4067b9) (fun _ => rfl) m active atPC step

noncomputable def row4067b9 : GateEffectSite :=
  effect_406720 0x4067b9, [0xc1, 0xe8, 0x10], 3, 13, 51, Img.Fn.f_406720.b13, 3,
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step 0x4067b9 0xe8 0x10 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact 0x4067b9 0xe8 0x10 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067b9 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067b9) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067bc :=
  step_of_row row4067b9 (next := 0x4067bc) (fun _ => rfl) m active atPC step

noncomputable def row4067bc : GateEffectSite :=
  effect_406720 0x4067bc, [0x39, 0xf8], 2, 13, 52, Img.Fn.f_406720.b13, 5,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_effect_step 0x4067bc 0xf8 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_effect_exact 0x4067bc 0xf8 (by decide +kernel)) tsc pf))

theorem step4067bc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067bc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067be :=
  step_of_row row4067bc (next := 0x4067be) (fun _ => rfl) m active atPC step

noncomputable def row4067c0 : GateEffectSite :=
  effect_406720 0x4067c0, [0x40, 0x38, 0xf8], 3, 14, 54, Img.Fn.f_406720.b14, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_r8_rex_effect_step 0x4067c0 0x40 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_r8_rex_effect_exact 0x4067c0 0x40 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067c0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067c0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067c3 :=
  step_of_row row4067c0 (next := 0x4067c3) (fun _ => rfl) m active atPC step

noncomputable def row4067c5 : GateEffectSite :=
  effect_406720 0x4067c5, [0x0f, 0xb7, 0xff], 3, 15, 56, Img.Fn.f_406720.b15, 1,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step 0x4067c5 0xff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact 0x4067c5 0xff (by decide +kernel)) tsc pf))

theorem step4067c5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067c5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067c8 :=
  step_of_row row4067c5 (next := 0x4067c8) (fun _ => rfl) m active atPC step

noncomputable def row4067c8 : GateEffectSite :=
  effect_406720 0x4067c8, [0xc1, 0xef, 0x08], 3, 15, 57, Img.Fn.f_406720.b15, 3,
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step 0x4067c8 0xef 0x8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact 0x4067c8 0xef 0x8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067c8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067c8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067cb :=
  step_of_row row4067c8 (next := 0x4067cb) (fun _ => rfl) m active atPC step

noncomputable def row4067cb : GateEffectSite :=
  effect_406720 0x4067cb, [0x0f, 0xb7, 0xc0], 3, 15, 58, Img.Fn.f_406720.b15, 5,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step 0x4067cb 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact 0x4067cb 0xc0 (by decide +kernel)) tsc pf))

theorem step4067cb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067cb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067ce :=
  step_of_row row4067cb (next := 0x4067ce) (fun _ => rfl) m active atPC step

noncomputable def row4067ce : GateEffectSite :=
  effect_406720 0x4067ce, [0xc1, 0xe8, 0x08], 3, 15, 59, Img.Fn.f_406720.b15, 7,
    (fun tsc pf => (StepEffectAt.of_model (shr_r32_imm8_effect_step 0x4067ce 0xe8 0x8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r32_imm8_effect_exact 0x4067ce 0xe8 0x8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067ce {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067ce) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067d1 :=
  step_of_row row4067ce (next := 0x4067d1) (fun _ => rfl) m active atPC step

noncomputable def row4067d1 : GateEffectSite :=
  effect_406720 0x4067d1, [0x66, 0x39, 0xf8], 3, 15, 60, Img.Fn.f_406720.b15, 9,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r16_r16_effect_step 0x4067d1 0xf8 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r16_r16_effect_exact 0x4067d1 0xf8 (by decide +kernel)) tsc pf))

theorem step4067d1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067d1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067d4 :=
  step_of_row row4067d1 (next := 0x4067d4) (fun _ => rfl) m active atPC step

noncomputable def row4067d6 : GateEffectSite :=
  effect_406720 0x4067d6, [0x31, 0xc0], 2, 16, 62, Img.Fn.f_406720.b16, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x4067d6 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x4067d6 0xc0 (by decide +kernel)) tsc pf))

theorem step4067d6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067d6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067d8 :=
  step_of_row row4067d6 (next := 0x4067d8) (fun _ => rfl) m active atPC step

noncomputable def row4067da : GateEffectSite :=
  effect_406720 0x4067da, [0x0f, 0xb6, 0xc0], 3, 17, 64, Img.Fn.f_406720.b17, 1,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r8_effect_step 0x4067da 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r8_effect_exact 0x4067da 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067da {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067da) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067dd :=
  step_of_row row4067da (next := 0x4067dd) (fun _ => rfl) m active atPC step

noncomputable def row4067dd : GateEffectSite :=
  effect_406720 0x4067dd, [0x40, 0x0f, 0xb6, 0xcf], 4, 17, 65, Img.Fn.f_406720.b17, 3,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r8_rex_effect_step 0x4067dd 0x40 (by decide +kernel) 0xcf (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r8_rex_effect_exact 0x4067dd 0x40 (by decide +kernel) 0xcf (by decide +kernel)) tsc pf))

theorem step4067dd {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067dd) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067e1 :=
  step_of_row row4067dd (next := 0x4067e1) (fun _ => rfl) m active atPC step

noncomputable def row4067e1 : GateEffectSite :=
  effect_406720 0x4067e1, [0x29, 0xc8], 2, 17, 66, Img.Fn.f_406720.b17, 5,
    (fun tsc pf => (StepEffectAt.of_model (sub_r32_r32_effect_step 0x4067e1 0xc8 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r32_r32_effect_exact 0x4067e1 0xc8 (by decide +kernel)) tsc pf))

theorem step4067e1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067e1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067e3 :=
  step_of_row row4067e1 (next := 0x4067e3) (fun _ => rfl) m active atPC step

noncomputable def row4067e3 : GateEffectSite :=
  effect_406720 0x4067e3, [0x48, 0x83, 0xc4, 0x10], 4, 18, 67, Img.Fn.f_406720.b18, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4067e3 0x48 0xc4 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4067e3 0x48 0xc4 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4067e3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067e3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067e7 :=
  step_of_row row4067e3 (next := 0x4067e7) (fun _ => rfl) m active atPC step

noncomputable def row4067e7 : GateEffectSite :=
  effect_406720 0x4067e7, [0x5b], 1, 18, 68, Img.Fn.f_406720.b18, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4067e7 0x5b (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4067e7 0x5b (by decide +kernel))) tsc pf))

theorem step4067e7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067e7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067e8 :=
  step_of_row row4067e7 (next := 0x4067e8) (fun _ => rfl) m active atPC step

noncomputable def row4067e8 : GateEffectSite :=
  effect_406720 0x4067e8, [0x41, 0x5c], 2, 18, 69, Img.Fn.f_406720.b18, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4067e8 0x41 0x5c (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4067e8 0x41 0x5c (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4067e8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067e8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067ea :=
  step_of_row row4067e8 (next := 0x4067ea) (fun _ => rfl) m active atPC step

noncomputable def row4067ea : GateEffectSite :=
  effect_406720 0x4067ea, [0x41, 0x5e], 2, 18, 70, Img.Fn.f_406720.b18, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4067ea 0x41 0x5e (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4067ea 0x41 0x5e (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4067ea {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067ea) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067ec :=
  step_of_row row4067ea (next := 0x4067ec) (fun _ => rfl) m active atPC step

noncomputable def row4067ec : GateEffectSite :=
  effect_406720 0x4067ec, [0x41, 0x5f], 2, 18, 71, Img.Fn.f_406720.b18, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4067ec 0x41 0x5f (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4067ec 0x41 0x5f (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4067ec {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067ec) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067ee :=
  step_of_row row4067ec (next := 0x4067ee) (fun _ => rfl) m active atPC step

noncomputable def row4067ee : GateEffectSite :=
  effect_406720 0x4067ee, [0x5d], 1, 18, 72, Img.Fn.f_406720.b18, 16,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4067ee 0x5d (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4067ee 0x5d (by decide +kernel))) tsc pf))

theorem step4067ee {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4067ee) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4067ef :=
  step_of_row row4067ee (next := 0x4067ef) (fun _ => rfl) m active atPC step

noncomputable def row406820 : GateEffectSite :=
  effect_406820 0x406820, [0x41, 0x89, 0xc9], 3, 0, 0, Img.Fn.f_406820.b0, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x406820 0x41 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x406820 0x41 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406820 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406820) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406823 :=
  step_of_row row406820 (next := 0x406823) (fun _ => rfl) m active atPC step

noncomputable def row406823 : GateEffectSite :=
  effect_406820 0x406823, [0x41, 0x83, 0xe1, 0x18], 4, 0, 1, Img.Fn.f_406820.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x406823 0x41 0xe1 0x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x406823 0x41 0xe1 0x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406823 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406823) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406827 :=
  step_of_row row406823 (next := 0x406827) (fun _ => rfl) m active atPC step

noncomputable def row406827 : GateEffectSite :=
  effect_406820 0x406827, [0x4e, 0x8d, 0x04, 0x0e], 4, 0, 2, Img.Fn.f_406820.b0, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x406827 0x4e (by decide +kernel) 0 (.sib 6 (some 9) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x406827 0x4e (by decide +kernel) 0 (.sib 6 (some 9) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406827 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406827) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40682b :=
  step_of_row row406827 (next := 0x40682b) (fun _ => rfl) m active atPC step

noncomputable def row40682b : GateEffectSite :=
  effect_406820 0x40682b, [0x4d, 0x85, 0xc9], 3, 0, 3, Img.Fn.f_406820.b0, 7,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x40682b 0x4d 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x40682b 0x4d 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40682b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40682b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40682e :=
  step_of_row row40682b (next := 0x40682e) (fun _ => rfl) m active atPC step

noncomputable def row406860 : GateEffectSite :=
  effect_406820 0x406860, [0x41, 0x89, 0xc9], 3, 5, 17, Img.Fn.f_406820.b5, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x406860 0x41 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x406860 0x41 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406860 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406860) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406863 :=
  step_of_row row406860 (next := 0x406863) (fun _ => rfl) m active atPC step

noncomputable def row406863 : GateEffectSite :=
  effect_406820 0x406863, [0x41, 0x83, 0xe1, 0x04], 4, 5, 18, Img.Fn.f_406820.b5, 3,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x406863 0x41 0xe1 0x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x406863 0x41 0xe1 0x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406863 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406863) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x406867 :=
  step_of_row row406863 (next := 0x406867) (fun _ => rfl) m active atPC step

noncomputable def row406867 : GateEffectSite :=
  effect_406820 0x406867, [0x4a, 0x8d, 0x04, 0x0e], 4, 5, 19, Img.Fn.f_406820.b5, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x406867 0x4a (by decide +kernel) 0 (.sib 6 (some 9) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x406867 0x4a (by decide +kernel) 0 (.sib 6 (some 9) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step406867 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x406867) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40686b :=
  step_of_row row406867 (next := 0x40686b) (fun _ => rfl) m active atPC step

noncomputable def row40686b : GateEffectSite :=
  effect_406820 0x40686b, [0x4d, 0x85, 0xc9], 3, 5, 20, Img.Fn.f_406820.b5, 7,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x40686b 0x4d 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x40686b 0x4d 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40686b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40686b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40686e :=
  step_of_row row40686b (next := 0x40686e) (fun _ => rfl) m active atPC step

noncomputable def row40689f : GateEffectSite :=
  effect_406820 0x40689f, [0x41, 0x89, 0xc9], 3, 10, 34, Img.Fn.f_406820.b10, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x40689f 0x41 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x40689f 0x41 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40689f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40689f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4068a2 :=
  step_of_row row40689f (next := 0x4068a2) (fun _ => rfl) m active atPC step

noncomputable def row4068a2 : GateEffectSite :=
  effect_406820 0x4068a2, [0x41, 0x83, 0xe1, 0x02], 4, 10, 35, Img.Fn.f_406820.b10, 4,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x4068a2 0x41 0xe1 0x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x4068a2 0x41 0xe1 0x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4068a2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4068a2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4068a6 :=
  step_of_row row4068a2 (next := 0x4068a6) (fun _ => rfl) m active atPC step

noncomputable def row4068e0 : GateEffectSite :=
  effect_406820 0x4068e0, [0x31, 0xc0], 2, 15, 49, Img.Fn.f_406820.b15, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x4068e0 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x4068e0 0xc0 (by decide +kernel)) tsc pf))

theorem step4068e0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4068e0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4068e2 :=
  step_of_row row4068e0 (next := 0x4068e2) (fun _ => rfl) m active atPC step

noncomputable def row4068e2 : GateEffectSite :=
  effect_406820 0x4068e2, [0xf6, 0xc1, 0x01], 3, 15, 50, Img.Fn.f_406820.b15, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r8_imm8_low_effect_step 0x4068e2 0xc1 0x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r8_imm8_low_effect_exact 0x4068e2 0xc1 0x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4068e2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4068e2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4068e5 :=
  step_of_row row4068e2 (next := 0x4068e5) (fun _ => rfl) m active atPC step

def straightList : List (BitVec 64 × BitVec 64) :=
  [(0x400160, 0x400163), (0x400163, 0x400166), (0x400166, 0x400169), (0x400169, 0x40016e), (0x400220, 0x400222), (0x400222, 0x400224),
   (0x400224, 0x400227), (0x400227, 0x40022a), (0x40022a, 0x40022d), (0x40022d, 0x400232), (0x400da8, 0x400daf), (0x400daf, 0x400db6),
   (0x400db6, 0x400dbb), (0x400dbb, 0x400dbe), (0x400dc3, 0x400dc8), (0x400dca, 0x400dcd), (0x400dcd, 0x400dd4), (0x400dd4, 0x400dd8),
   (0x400dda, 0x400ddd), (0x400ddd, 0x400de0), (0x400de0, 0x400de3), (0x400de5, 0x400de9), (0x400deb, 0x400df2), (0x400df2, 0x400df5),
   (0x400df5, 0x400df9), (0x400df9, 0x400dfd), (0x400dfd, 0x400e01), (0x400e01, 0x400e05), (0x400e05, 0x400e09), (0x400e09, 0x400e0d),
   (0x400e0d, 0x400e11), (0x400e11, 0x400e15), (0x400e15, 0x400e18), (0x400e1a, 0x400e1d), (0x400e23, 0x400e2a), (0x40108a, 0x401091),
   (0x401091, 0x401094), (0x401094, 0x401098), (0x401098, 0x40109c), (0x40109c, 0x4010a0), (0x4010a0, 0x4010a4), (0x4010a4, 0x4010a8),
   (0x4010a8, 0x4010ac), (0x4010ac, 0x4010b0), (0x4010b0, 0x4010b4), (0x4010b4, 0x4010b8), (0x4010b8, 0x4010bc), (0x4010bc, 0x4010c0),
   (0x4010c0, 0x4010c4), (0x4010c4, 0x4010c8), (0x4010c8, 0x4010cc), (0x4010cc, 0x4010d0), (0x4010d0, 0x4010d4), (0x4010d4, 0x4010d8),
   (0x4010d8, 0x4010dc), (0x4010dc, 0x4010e0), (0x4010e0, 0x4010e6), (0x4010e8, 0x4010ed), (0x4010ef, 0x4010f2), (0x4010f2, 0x4010f9),
   (0x4010f9, 0x4010fd), (0x4010ff, 0x401102), (0x401102, 0x401105), (0x401105, 0x401108), (0x40110a, 0x40110e), (0x401110, 0x401117),
   (0x401117, 0x40111a), (0x40111a, 0x40111e), (0x40111e, 0x401122), (0x401122, 0x401126), (0x401126, 0x40112a), (0x40112a, 0x40112e),
   (0x40112e, 0x401132), (0x401132, 0x401136), (0x401136, 0x40113a), (0x40113a, 0x40113d), (0x40113f, 0x401146), (0x4066d0, 0x4066d3),
   (0x4066d3, 0x4066d6), (0x4066d6, 0x4066da), (0x4066da, 0x4066e4), (0x4066e4, 0x4066e8), (0x4066e8, 0x4066ea), (0x4066ea, 0x4066ec),
   (0x4066ec, 0x4066ef), (0x4066ef, 0x4066f2), (0x4066f2, 0x4066f6), (0x4066f6, 0x4066f9), (0x4066f9, 0x4066fc), (0x4066fc, 0x406700),
   (0x406700, 0x406704), (0x406706, 0x406709), (0x40670c, 0x40670f), (0x406711, 0x406714), (0x406720, 0x406721), (0x406721, 0x406724),
   (0x406724, 0x406726), (0x406726, 0x406728), (0x406728, 0x40672a), (0x40672a, 0x40672b), (0x40672b, 0x40672f), (0x40672f, 0x406732),
   (0x406732, 0x406735), (0x406735, 0x406738), (0x406738, 0x40673b), (0x40673b, 0x40673f), (0x406741, 0x406745), (0x406745, 0x406749),
   (0x406749, 0x40674c), (0x40674c, 0x406750), (0x406750, 0x406754), (0x406754, 0x406759), (0x406759, 0x40675d), (0x40675d, 0x406762),
   (0x406762, 0x406765), (0x406765, 0x406768), (0x406768, 0x40676b), (0x40676b, 0x40676e), (0x40676e, 0x406771), (0x406773, 0x406777),
   (0x406777, 0x40677a), (0x40677c, 0x40677f), (0x40677f, 0x406782), (0x406782, 0x406785), (0x406785, 0x406789), (0x406790, 0x406793),
   (0x406795, 0x406798), (0x40679a, 0x40679d), (0x40679d, 0x4067a0), (0x4067a0, 0x4067a2), (0x4067a4, 0x4067a8), (0x4067a8, 0x4067ac),
   (0x4067ac, 0x4067af), (0x4067b1, 0x4067b4), (0x4067b6, 0x4067b9), (0x4067b9, 0x4067bc), (0x4067bc, 0x4067be), (0x4067c0, 0x4067c3),
   (0x4067c5, 0x4067c8), (0x4067c8, 0x4067cb), (0x4067cb, 0x4067ce), (0x4067ce, 0x4067d1), (0x4067d1, 0x4067d4), (0x4067d6, 0x4067d8),
   (0x4067da, 0x4067dd), (0x4067dd, 0x4067e1), (0x4067e1, 0x4067e3), (0x4067e3, 0x4067e7), (0x4067e7, 0x4067e8), (0x4067e8, 0x4067ea),
   (0x4067ea, 0x4067ec), (0x4067ec, 0x4067ee), (0x4067ee, 0x4067ef), (0x406820, 0x406823), (0x406823, 0x406827), (0x406827, 0x40682b),
   (0x40682b, 0x40682e), (0x406860, 0x406863), (0x406863, 0x406867), (0x406867, 0x40686b), (0x40686b, 0x40686e), (0x40689f, 0x4068a2),
   (0x4068a2, 0x4068a6), (0x4068e0, 0x4068e2), (0x4068e2, 0x4068e5)]

set_option maxRecDepth 16384 in
theorem straight_step {pc next : BitVec 64} (mem : (pc, next) ∈ straightList)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = next := by
  simp only [straightList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact step400160 m active atPC step
  · exact step400163 m active atPC step
  · exact step400166 m active atPC step
  · exact step400169 m active atPC step
  · exact step400220 m active atPC step
  · exact step400222 m active atPC step
  · exact step400224 m active atPC step
  · exact step400227 m active atPC step
  · exact step40022a m active atPC step
  · exact step40022d m active atPC step
  · exact step400da8 m active atPC step
  · exact step400daf m active atPC step
  · exact step400db6 m active atPC step
  · exact step400dbb m active atPC step
  · exact step400dc3 m active atPC step
  · exact step400dca m active atPC step
  · exact step400dcd m active atPC step
  · exact step400dd4 m active atPC step
  · exact step400dda m active atPC step
  · exact step400ddd m active atPC step
  · exact step400de0 m active atPC step
  · exact step400de5 m active atPC step
  · exact step400deb m active atPC step
  · exact step400df2 m active atPC step
  · exact step400df5 m active atPC step
  · exact step400df9 m active atPC step
  · exact step400dfd m active atPC step
  · exact step400e01 m active atPC step
  · exact step400e05 m active atPC step
  · exact step400e09 m active atPC step
  · exact step400e0d m active atPC step
  · exact step400e11 m active atPC step
  · exact step400e15 m active atPC step
  · exact step400e1a m active atPC step
  · exact step400e23 m active atPC step
  · exact step40108a m active atPC step
  · exact step401091 m active atPC step
  · exact step401094 m active atPC step
  · exact step401098 m active atPC step
  · exact step40109c m active atPC step
  · exact step4010a0 m active atPC step
  · exact step4010a4 m active atPC step
  · exact step4010a8 m active atPC step
  · exact step4010ac m active atPC step
  · exact step4010b0 m active atPC step
  · exact step4010b4 m active atPC step
  · exact step4010b8 m active atPC step
  · exact step4010bc m active atPC step
  · exact step4010c0 m active atPC step
  · exact step4010c4 m active atPC step
  · exact step4010c8 m active atPC step
  · exact step4010cc m active atPC step
  · exact step4010d0 m active atPC step
  · exact step4010d4 m active atPC step
  · exact step4010d8 m active atPC step
  · exact step4010dc m active atPC step
  · exact step4010e0 m active atPC step
  · exact step4010e8 m active atPC step
  · exact step4010ef m active atPC step
  · exact step4010f2 m active atPC step
  · exact step4010f9 m active atPC step
  · exact step4010ff m active atPC step
  · exact step401102 m active atPC step
  · exact step401105 m active atPC step
  · exact step40110a m active atPC step
  · exact step401110 m active atPC step
  · exact step401117 m active atPC step
  · exact step40111a m active atPC step
  · exact step40111e m active atPC step
  · exact step401122 m active atPC step
  · exact step401126 m active atPC step
  · exact step40112a m active atPC step
  · exact step40112e m active atPC step
  · exact step401132 m active atPC step
  · exact step401136 m active atPC step
  · exact step40113a m active atPC step
  · exact step40113f m active atPC step
  · exact step4066d0 m active atPC step
  · exact step4066d3 m active atPC step
  · exact step4066d6 m active atPC step
  · exact step4066da m active atPC step
  · exact step4066e4 m active atPC step
  · exact step4066e8 m active atPC step
  · exact step4066ea m active atPC step
  · exact step4066ec m active atPC step
  · exact step4066ef m active atPC step
  · exact step4066f2 m active atPC step
  · exact step4066f6 m active atPC step
  · exact step4066f9 m active atPC step
  · exact step4066fc m active atPC step
  · exact step406700 m active atPC step
  · exact step406706 m active atPC step
  · exact step40670c m active atPC step
  · exact step406711 m active atPC step
  · exact step406720 m active atPC step
  · exact step406721 m active atPC step
  · exact step406724 m active atPC step
  · exact step406726 m active atPC step
  · exact step406728 m active atPC step
  · exact step40672a m active atPC step
  · exact step40672b m active atPC step
  · exact step40672f m active atPC step
  · exact step406732 m active atPC step
  · exact step406735 m active atPC step
  · exact step406738 m active atPC step
  · exact step40673b m active atPC step
  · exact step406741 m active atPC step
  · exact step406745 m active atPC step
  · exact step406749 m active atPC step
  · exact step40674c m active atPC step
  · exact step406750 m active atPC step
  · exact step406754 m active atPC step
  · exact step406759 m active atPC step
  · exact step40675d m active atPC step
  · exact step406762 m active atPC step
  · exact step406765 m active atPC step
  · exact step406768 m active atPC step
  · exact step40676b m active atPC step
  · exact step40676e m active atPC step
  · exact step406773 m active atPC step
  · exact step406777 m active atPC step
  · exact step40677c m active atPC step
  · exact step40677f m active atPC step
  · exact step406782 m active atPC step
  · exact step406785 m active atPC step
  · exact step406790 m active atPC step
  · exact step406795 m active atPC step
  · exact step40679a m active atPC step
  · exact step40679d m active atPC step
  · exact step4067a0 m active atPC step
  · exact step4067a4 m active atPC step
  · exact step4067a8 m active atPC step
  · exact step4067ac m active atPC step
  · exact step4067b1 m active atPC step
  · exact step4067b6 m active atPC step
  · exact step4067b9 m active atPC step
  · exact step4067bc m active atPC step
  · exact step4067c0 m active atPC step
  · exact step4067c5 m active atPC step
  · exact step4067c8 m active atPC step
  · exact step4067cb m active atPC step
  · exact step4067ce m active atPC step
  · exact step4067d1 m active atPC step
  · exact step4067d6 m active atPC step
  · exact step4067da m active atPC step
  · exact step4067dd m active atPC step
  · exact step4067e1 m active atPC step
  · exact step4067e3 m active atPC step
  · exact step4067e7 m active atPC step
  · exact step4067e8 m active atPC step
  · exact step4067ea m active atPC step
  · exact step4067ec m active atPC step
  · exact step4067ee m active atPC step
  · exact step406820 m active atPC step
  · exact step406823 m active atPC step
  · exact step406827 m active atPC step
  · exact step40682b m active atPC step
  · exact step406860 m active atPC step
  · exact step406863 m active atPC step
  · exact step406867 m active atPC step
  · exact step40686b m active atPC step
  · exact step40689f m active atPC step
  · exact step4068a2 m active atPC step
  · exact step4068e0 m active atPC step
  · exact step4068e2 m active atPC step

end ProvableZdr.Gate.Proof.Receive.WeightsRowsA
