import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.And.Generated.Imm8.Triple
import X86Proofs.Instructions.Bswap.Generated.R.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.MR.Triple
import X86Proofs.Instructions.Mov.Generated.RM.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movsxd.Generated.RM32.Triple
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Img.Fn.f_4011a0

namespace ProvableZdr.Gate.Proof.Receive.WeightsRowsB
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup

local macro "effect_4011a0 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,$blk,$idx,($body Img.place_f_4011a0)⟩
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

noncomputable def row40133a : GateEffectSite :=
  effect_4011a0 0x40133a, [0x48, 0x81, 0xf9, 0x11, 0x00, 0x10, 0x00], 7, 18, 89, Img.Fn.f_4011a0.b18, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x40133a 0x48 0xf9 0x100011 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x40133a 0x48 0xf9 0x100011 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40133a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40133a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401341 :=
  step_of_row row40133a (next := 0x401341) (fun _ => rfl) m active atPC step

noncomputable def row401347 : GateEffectSite :=
  effect_4011a0 0x401347, [0x8b, 0x83, 0x98, 0x30, 0x10, 0x00], 6, 19, 91, Img.Fn.f_4011a0.b19, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data 0x401347 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data 0x401347 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step401347 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401347) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40134d :=
  step_of_row row401347 (next := 0x40134d) (fun _ => rfl) m active atPC step

noncomputable def row40134d : GateEffectSite :=
  effect_4011a0 0x40134d, [0x48, 0x0f, 0xc8], 3, 19, 92, Img.Fn.f_4011a0.b19, 3,
    (fun tsc pf => (StepEffectAt.of_model (bswap_r64_effect_step 0x40134d 0x48 (by decide +kernel) 0xc8 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (bswap_r64_effect_exact 0x40134d 0x48 (by decide +kernel) 0xc8 (by decide +kernel)) tsc pf))

theorem step40134d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40134d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401350 :=
  step_of_row row40134d (next := 0x401350) (fun _ => rfl) m active atPC step

noncomputable def row401350 : GateEffectSite :=
  effect_4011a0 0x401350, [0xc7, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], 11, 19, 93, Img.Fn.f_4011a0.b19, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x401350 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x401350 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401350 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401350) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40135b :=
  step_of_row row401350 (next := 0x40135b) (fun _ => rfl) m active atPC step

noncomputable def row40135b : GateEffectSite :=
  effect_4011a0 0x40135b, [0x48, 0x89, 0x84, 0x24, 0xe4, 0x01, 0x00, 0x00], 8, 19, 94, Img.Fn.f_4011a0.b19, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x40135b 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1e4)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x40135b 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1e4)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step40135b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40135b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401363 :=
  step_of_row row40135b (next := 0x401363) (fun _ => rfl) m active atPC step

noncomputable def row401363 : GateEffectSite :=
  effect_4011a0 0x401363, [0x48, 0x83, 0xf9, 0x10], 4, 19, 95, Img.Fn.f_4011a0.b19, 7,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x401363 0x48 0xf9 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x401363 0x48 0xf9 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401363 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401363) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401367 :=
  step_of_row row401363 (next := 0x401367) (fun _ => rfl) m active atPC step

noncomputable def row40136d : GateEffectSite :=
  effect_4011a0 0x40136d, [0x4c, 0x8d, 0xb3, 0x80, 0x30, 0x00, 0x00], 7, 20, 97, Img.Fn.f_4011a0.b20, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40136d 0x4c (by decide +kernel) 6 (.base 3 (.d32 0x3080)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40136d 0x4c (by decide +kernel) 6 (.base 3 (.d32 0x3080)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40136d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40136d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401374 :=
  step_of_row row40136d (next := 0x401374) (fun _ => rfl) m active atPC step

noncomputable def row401374 : GateEffectSite :=
  effect_4011a0 0x401374, [0x48, 0x8d, 0xbb, 0x60, 0x30, 0x00, 0x00], 7, 20, 98, Img.Fn.f_4011a0.b20, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x401374 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x3060)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x401374 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x3060)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401374 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401374) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40137b :=
  step_of_row row401374 (next := 0x40137b) (fun _ => rfl) m active atPC step

noncomputable def row40137b : GateEffectSite :=
  effect_4011a0 0x40137b, [0x48, 0x8d, 0xb4, 0x24, 0xe0, 0x01, 0x00, 0x00], 8, 20, 99, Img.Fn.f_4011a0.b20, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40137b 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40137b 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40137b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40137b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401383 :=
  step_of_row row40137b (next := 0x401383) (fun _ => rfl) m active atPC step

noncomputable def row401383 : GateEffectSite :=
  effect_4011a0 0x401383, [0x49, 0x89, 0xc9], 3, 20, 100, Img.Fn.f_4011a0.b20, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401383 0x49 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401383 0x49 0xc9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401383 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401383) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401386 :=
  step_of_row row401383 (next := 0x401386) (fun _ => rfl) m active atPC step

noncomputable def row401386 : GateEffectSite :=
  effect_4011a0 0x401386, [0xb9, 0x08, 0x00, 0x00, 0x00], 5, 20, 101, Img.Fn.f_4011a0.b20, 9,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401386 0xb9 (by decide +kernel) 0x8) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401386 0xb9 (by decide +kernel) 0x8) tsc pf))

theorem step401386 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401386) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40138b :=
  step_of_row row401386 (next := 0x40138b) (fun _ => rfl) m active atPC step

noncomputable def row40138b : GateEffectSite :=
  effect_4011a0 0x40138b, [0x48, 0xc7, 0xc2, 0xd0, 0x70, 0x40, 0x00], 7, 20, 102, Img.Fn.f_4011a0.b20, 11,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x40138b 0x48 0xc2 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4070d0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x40138b 0x48 0xc2 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4070d0) tsc pf))

theorem step40138b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40138b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401392 :=
  step_of_row row40138b (next := 0x401392) (fun _ => rfl) m active atPC step

noncomputable def row401392 : GateEffectSite :=
  effect_4011a0 0x401392, [0x4d, 0x89, 0xf0], 3, 20, 103, Img.Fn.f_4011a0.b20, 13,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401392 0x4d 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401392 0x4d 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401392 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401392) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401395 :=
  step_of_row row401392 (next := 0x401395) (fun _ => rfl) m active atPC step

noncomputable def row401395 : GateEffectSite :=
  effect_4011a0 0x401395, [0x4d, 0x89, 0xcf], 3, 20, 104, Img.Fn.f_4011a0.b20, 15,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401395 0x4d 0xcf (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401395 0x4d 0xcf (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401395 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401395) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401398 :=
  step_of_row row401395 (next := 0x401398) (fun _ => rfl) m active atPC step

noncomputable def row40139d : GateEffectSite :=
  effect_4011a0 0x40139d, [0x4c, 0x89, 0xf9], 3, 21, 106, Img.Fn.f_4011a0.b21, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40139d 0x4c 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40139d 0x4c 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40139d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40139d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013a0 :=
  step_of_row row40139d (next := 0x4013a0) (fun _ => rfl) m active atPC step

noncomputable def row4013a0 : GateEffectSite :=
  effect_4011a0 0x4013a0, [0x85, 0xc0], 2, 21, 107, Img.Fn.f_4011a0.b21, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step 0x4013a0 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact 0x4013a0 0xc0 (by decide +kernel)) tsc pf))

theorem step4013a0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013a0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013a2 :=
  step_of_row row4013a0 (next := 0x4013a2) (fun _ => rfl) m active atPC step

noncomputable def row4013a8 : GateEffectSite :=
  effect_4011a0 0x4013a8, [0x4c, 0x89, 0xfa], 3, 22, 109, Img.Fn.f_4011a0.b22, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4013a8 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4013a8 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013a8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013a8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013ab :=
  step_of_row row4013a8 (next := 0x4013ab) (fun _ => rfl) m active atPC step

noncomputable def row4013ab : GateEffectSite :=
  effect_4011a0 0x4013ab, [0x4c, 0x89, 0xf0], 3, 22, 110, Img.Fn.f_4011a0.b22, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4013ab 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4013ab 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013ab {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013ab) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013ae :=
  step_of_row row4013ab (next := 0x4013ae) (fun _ => rfl) m active atPC step

noncomputable def row4013ae : GateEffectSite :=
  effect_4011a0 0x4013ae, [0x48, 0x83, 0xe2, 0x07], 4, 22, 111, Img.Fn.f_4011a0.b22, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x4013ae 0x48 0xe2 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x4013ae 0x48 0xe2 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013ae {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013ae) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013b2 :=
  step_of_row row4013ae (next := 0x4013b2) (fun _ => rfl) m active atPC step

noncomputable def row4013b4 : GateEffectSite :=
  effect_4011a0 0x4013b4, [0x4c, 0x89, 0xf0], 3, 23, 113, Img.Fn.f_4011a0.b23, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4013b4 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4013b4 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013b4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013b4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013b7 :=
  step_of_row row4013b4 (next := 0x4013b7) (fun _ => rfl) m active atPC step

noncomputable def row4013b7 : GateEffectSite :=
  effect_4011a0 0x4013b7, [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00], 9, 23, 114, Img.Fn.f_4011a0.b23, 2,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x4013b7 [0x66] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x4013b7 [0x66] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013b7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013b7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013c0 :=
  step_of_row row4013b7 (next := 0x4013c0) (fun _ => rfl) m active atPC step

noncomputable def row4013c0 : GateEffectSite :=
  effect_4011a0 0x4013c0, [0xc6, 0x00, 0x00], 3, 24, 115, Img.Fn.f_4011a0.b24, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013c0 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013c0 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013c0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013c0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013c3 :=
  step_of_row row4013c0 (next := 0x4013c3) (fun _ => rfl) m active atPC step

noncomputable def row4013c3 : GateEffectSite :=
  effect_4011a0 0x4013c3, [0x48, 0xff, 0xc0], 3, 24, 116, Img.Fn.f_4011a0.b24, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x4013c3 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x4013c3 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013c3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013c3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013c6 :=
  step_of_row row4013c3 (next := 0x4013c6) (fun _ => rfl) m active atPC step

noncomputable def row4013c6 : GateEffectSite :=
  effect_4011a0 0x4013c6, [0x48, 0xff, 0xca], 3, 24, 117, Img.Fn.f_4011a0.b24, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x4013c6 0x48 0xca (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x4013c6 0x48 0xca (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013c6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013c6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013c9 :=
  step_of_row row4013c6 (next := 0x4013c9) (fun _ => rfl) m active atPC step

noncomputable def row4013cb : GateEffectSite :=
  effect_4011a0 0x4013cb, [0x49, 0x01, 0xce], 3, 25, 119, Img.Fn.f_4011a0.b25, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x4013cb 0x49 0xce (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x4013cb 0x49 0xce (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013cb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013cb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013ce :=
  step_of_row row4013cb (next := 0x4013ce) (fun _ => rfl) m active atPC step

noncomputable def row4013ce : GateEffectSite :=
  effect_4011a0 0x4013ce, [0x66, 0x90], 2, 25, 120, Img.Fn.f_4011a0.b25, 2,
    (fun tsc pf => (StepEffectAt.of_model (nop_66_effect_step 0x4013ce) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_66_effect_exact 0x4013ce) tsc pf))

theorem step4013ce {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013ce) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013d0 :=
  step_of_row row4013ce (next := 0x4013d0) (fun _ => rfl) m active atPC step

noncomputable def row4013d0 : GateEffectSite :=
  effect_4011a0 0x4013d0, [0xc6, 0x00, 0x00], 3, 26, 121, Img.Fn.f_4011a0.b26, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013d0 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013d0 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013d0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013d0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013d3 :=
  step_of_row row4013d0 (next := 0x4013d3) (fun _ => rfl) m active atPC step

noncomputable def row4013d3 : GateEffectSite :=
  effect_4011a0 0x4013d3, [0xc6, 0x40, 0x01, 0x00], 4, 26, 122, Img.Fn.f_4011a0.b26, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013d3 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013d3 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013d3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013d3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013d7 :=
  step_of_row row4013d3 (next := 0x4013d7) (fun _ => rfl) m active atPC step

noncomputable def row4013d7 : GateEffectSite :=
  effect_4011a0 0x4013d7, [0xc6, 0x40, 0x02, 0x00], 4, 26, 123, Img.Fn.f_4011a0.b26, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013d7 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013d7 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013d7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013d7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013db :=
  step_of_row row4013d7 (next := 0x4013db) (fun _ => rfl) m active atPC step

noncomputable def row4013db : GateEffectSite :=
  effect_4011a0 0x4013db, [0xc6, 0x40, 0x03, 0x00], 4, 26, 124, Img.Fn.f_4011a0.b26, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013db (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013db (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013db {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013db) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013df :=
  step_of_row row4013db (next := 0x4013df) (fun _ => rfl) m active atPC step

noncomputable def row4013df : GateEffectSite :=
  effect_4011a0 0x4013df, [0xc6, 0x40, 0x04, 0x00], 4, 26, 125, Img.Fn.f_4011a0.b26, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013df (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013df (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013df {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013df) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013e3 :=
  step_of_row row4013df (next := 0x4013e3) (fun _ => rfl) m active atPC step

noncomputable def row4013e3 : GateEffectSite :=
  effect_4011a0 0x4013e3, [0xc6, 0x40, 0x05, 0x00], 4, 26, 126, Img.Fn.f_4011a0.b26, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013e3 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013e3 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013e3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013e3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013e7 :=
  step_of_row row4013e3 (next := 0x4013e7) (fun _ => rfl) m active atPC step

noncomputable def row4013e7 : GateEffectSite :=
  effect_4011a0 0x4013e7, [0xc6, 0x40, 0x06, 0x00], 4, 26, 127, Img.Fn.f_4011a0.b26, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013e7 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013e7 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013e7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013e7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013eb :=
  step_of_row row4013e7 (next := 0x4013eb) (fun _ => rfl) m active atPC step

noncomputable def row4013eb : GateEffectSite :=
  effect_4011a0 0x4013eb, [0xc6, 0x40, 0x07, 0x00], 4, 26, 128, Img.Fn.f_4011a0.b26, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4013eb (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4013eb (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step4013eb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013eb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013ef :=
  step_of_row row4013eb (next := 0x4013ef) (fun _ => rfl) m active atPC step

noncomputable def row4013ef : GateEffectSite :=
  effect_4011a0 0x4013ef, [0x48, 0x83, 0xc0, 0x08], 4, 26, 129, Img.Fn.f_4011a0.b26, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4013ef 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4013ef 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013ef {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013ef) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013f3 :=
  step_of_row row4013ef (next := 0x4013f3) (fun _ => rfl) m active atPC step

noncomputable def row4013f3 : GateEffectSite :=
  effect_4011a0 0x4013f3, [0x4c, 0x39, 0xf0], 3, 26, 130, Img.Fn.f_4011a0.b26, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4013f3 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4013f3 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4013f3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4013f3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4013f6 :=
  step_of_row row4013f3 (next := 0x4013f6) (fun _ => rfl) m active atPC step

noncomputable def row402bd8 : GateEffectSite :=
  effect_4011a0 0x402bd8, [0x31, 0xc0], 2, 62, 939, Img.Fn.f_4011a0.b62, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x402bd8 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x402bd8 0xc0 (by decide +kernel)) tsc pf))

theorem step402bd8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x402bd8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x402bda :=
  step_of_row row402bd8 (next := 0x402bda) (fun _ => rfl) m active atPC step

noncomputable def row403111 : GateEffectSite :=
  effect_4011a0 0x403111, [0x49, 0x83, 0xc7, 0xf0], 4, 118, 1172, Img.Fn.f_4011a0.b118, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x403111 0x49 0xc7 0xf0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x403111 0x49 0xc7 0xf0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step403111 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403111) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403115 :=
  step_of_row row403111 (next := 0x403115) (fun _ => rfl) m active atPC step

noncomputable def row403115 : GateEffectSite :=
  effect_4011a0 0x403115, [0x8b, 0x83, 0x98, 0x30, 0x10, 0x00], 6, 118, 1173, Img.Fn.f_4011a0.b118, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data 0x403115 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data 0x403115 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step403115 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403115) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40311b :=
  step_of_row row403115 (next := 0x40311b) (fun _ => rfl) m active atPC step

noncomputable def row40311b : GateEffectSite :=
  effect_4011a0 0x40311b, [0x85, 0xc0], 2, 118, 1174, Img.Fn.f_4011a0.b118, 5,
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step 0x40311b 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact 0x40311b 0xc0 (by decide +kernel)) tsc pf))

theorem step40311b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40311b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40311d :=
  step_of_row row40311b (next := 0x40311d) (fun _ => rfl) m active atPC step

noncomputable def row40311f : GateEffectSite :=
  effect_4011a0 0x40311f, [0x4d, 0x85, 0xff], 3, 119, 1176, Img.Fn.f_4011a0.b119, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x40311f 0x4d 0xff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x40311f 0x4d 0xff (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40311f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40311f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403122 :=
  step_of_row row40311f (next := 0x403122) (fun _ => rfl) m active atPC step

noncomputable def row40312d : GateEffectSite :=
  effect_4011a0 0x40312d, [0x48, 0x8d, 0xbc, 0x24, 0x04, 0x02, 0x00, 0x00], 8, 121, 1179, Img.Fn.f_4011a0.b121, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40312d 0x48 (by decide +kernel) 7 (.sib 4 none 0 (.d32 0x204)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40312d 0x48 (by decide +kernel) 7 (.sib 4 none 0 (.d32 0x204)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40312d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40312d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403135 :=
  step_of_row row40312d (next := 0x403135) (fun _ => rfl) m active atPC step

noncomputable def row403135 : GateEffectSite :=
  effect_4011a0 0x403135, [0xba, 0xdc, 0x00, 0x00, 0x00], 5, 121, 1180, Img.Fn.f_4011a0.b121, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x403135 0xba (by decide +kernel) 0xdc) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x403135 0xba (by decide +kernel) 0xdc) tsc pf))

theorem step403135 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403135) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40313a :=
  step_of_row row403135 (next := 0x40313a) (fun _ => rfl) m active atPC step

noncomputable def row40313a : GateEffectSite :=
  effect_4011a0 0x40313a, [0x31, 0xf6], 2, 121, 1181, Img.Fn.f_4011a0.b121, 5,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x40313a 0xf6 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x40313a 0xf6 (by decide +kernel)) tsc pf))

theorem step40313a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40313a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40313c :=
  step_of_row row40313a (next := 0x40313c) (fun _ => rfl) m active atPC step

noncomputable def row40313c : GateEffectSite :=
  effect_4011a0 0x40313c, [0x49, 0x89, 0xcc], 3, 121, 1182, Img.Fn.f_4011a0.b121, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40313c 0x49 0xcc (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40313c 0x49 0xcc (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40313c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40313c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40313f :=
  step_of_row row40313c (next := 0x40313f) (fun _ => rfl) m active atPC step

noncomputable def row403145 : GateEffectSite :=
  effect_4011a0 0x403145, [0x48, 0xb8, 0x32, 0x34, 0x6b, 0x61, 0x02, 0x00, 0x00, 0x00], 10, 122, 1184, Img.Fn.f_4011a0.b122, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x403145 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x2616b3432) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x403145 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x2616b3432) tsc pf))

theorem step403145 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403145) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40314f :=
  step_of_row row403145 (next := 0x40314f) (fun _ => rfl) m active atPC step

noncomputable def row40314f : GateEffectSite :=
  effect_4011a0 0x40314f, [0x48, 0x89, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00], 8, 122, 1185, Img.Fn.f_4011a0.b122, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x40314f 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x40314f 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step40314f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40314f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403157 :=
  step_of_row row40314f (next := 0x403157) (fun _ => rfl) m active atPC step

noncomputable def row403157 : GateEffectSite :=
  effect_4011a0 0x403157, [0x48, 0xb8, 0x00, 0x10, 0x00, 0x00, 0x00, 0x2b, 0x00, 0x00], 10, 122, 1186, Img.Fn.f_4011a0.b122, 4,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x403157 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x2b0000001000) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x403157 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x2b0000001000) tsc pf))

theorem step403157 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403157) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403161 :=
  step_of_row row403157 (next := 0x403161) (fun _ => rfl) m active atPC step

noncomputable def row403161 : GateEffectSite :=
  effect_4011a0 0x403161, [0x48, 0x89, 0x84, 0x24, 0xe8, 0x01, 0x00, 0x00], 8, 122, 1187, Img.Fn.f_4011a0.b122, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x403161 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1e8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x403161 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1e8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step403161 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403161) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403169 :=
  step_of_row row403161 (next := 0x403169) (fun _ => rfl) m active atPC step

noncomputable def row403169 : GateEffectSite :=
  effect_4011a0 0x403169, [0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x20, 0x00, 0x00, 0x00], 10, 122, 1188, Img.Fn.f_4011a0.b122, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x403169 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x2000000020) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x403169 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x2000000020) tsc pf))

theorem step403169 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403169) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403173 :=
  step_of_row row403169 (next := 0x403173) (fun _ => rfl) m active atPC step

noncomputable def row403173 : GateEffectSite :=
  effect_4011a0 0x403173, [0x48, 0x89, 0x84, 0x24, 0xf0, 0x01, 0x00, 0x00], 8, 122, 1189, Img.Fn.f_4011a0.b122, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x403173 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1f0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x403173 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1f0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step403173 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403173) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40317b :=
  step_of_row row403173 (next := 0x40317b) (fun _ => rfl) m active atPC step

noncomputable def row40317b : GateEffectSite :=
  effect_4011a0 0x40317b, [0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x7d, 0x00, 0x00], 10, 122, 1190, Img.Fn.f_4011a0.b122, 10,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x40317b 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x7d0000000020) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x40317b 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0x7d0000000020) tsc pf))

theorem step40317b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40317b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403185 :=
  step_of_row row40317b (next := 0x403185) (fun _ => rfl) m active atPC step

noncomputable def row403185 : GateEffectSite :=
  effect_4011a0 0x403185, [0x48, 0x89, 0x84, 0x24, 0xf8, 0x01, 0x00, 0x00], 8, 122, 1191, Img.Fn.f_4011a0.b122, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x403185 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1f8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x403185 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0x1f8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step403185 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403185) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40318d :=
  step_of_row row403185 (next := 0x40318d) (fun _ => rfl) m active atPC step

noncomputable def row40318d : GateEffectSite :=
  effect_4011a0 0x40318d, [0xc7, 0x84, 0x24, 0x00, 0x02, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00], 11, 122, 1192, Img.Fn.f_4011a0.b122, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x40318d (.sib 4 none 0 (.d32 0x200)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x40318d (.sib 4 none 0 (.d32 0x200)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1000)) tsc pf))

theorem step40318d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40318d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403198 :=
  step_of_row row40318d (next := 0x403198) (fun _ => rfl) m active atPC step

noncomputable def row403198 : GateEffectSite :=
  effect_4011a0 0x403198, [0xc6, 0x84, 0x24, 0x05, 0x02, 0x00, 0x00, 0x40], 8, 122, 1193, Img.Fn.f_4011a0.b122, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403198 (.sib 4 none 0 (.d32 0x205)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x40)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403198 (.sib 4 none 0 (.d32 0x205)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x40)) tsc pf))

theorem step403198 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403198) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031a0 :=
  step_of_row row403198 (next := 0x4031a0) (fun _ => rfl) m active atPC step

noncomputable def row4031a0 : GateEffectSite :=
  effect_4011a0 0x4031a0, [0x49, 0x81, 0xfc, 0x0f, 0x01, 0x00, 0x00], 7, 122, 1194, Img.Fn.f_4011a0.b122, 16,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x4031a0 0x49 0xfc 0x10f (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x4031a0 0x49 0xfc 0x10f (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031a0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031a0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031a7 :=
  step_of_row row4031a0 (next := 0x4031a7) (fun _ => rfl) m active atPC step

noncomputable def row4031ad : GateEffectSite :=
  effect_4011a0 0x4031ad, [0x48, 0x8d, 0xb4, 0x24, 0xe0, 0x01, 0x00, 0x00], 8, 123, 1196, Img.Fn.f_4011a0.b123, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x4031ad 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x4031ad 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031ad {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031ad) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031b5 :=
  step_of_row row4031ad (next := 0x4031b5) (fun _ => rfl) m active atPC step

noncomputable def row4031b5 : GateEffectSite :=
  effect_4011a0 0x4031b5, [0xba, 0x00, 0x01, 0x00, 0x00], 5, 123, 1197, Img.Fn.f_4011a0.b123, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x4031b5 0xba (by decide +kernel) 0x100) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x4031b5 0xba (by decide +kernel) 0x100) tsc pf))

theorem step4031b5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031b5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031ba :=
  step_of_row row4031b5 (next := 0x4031ba) (fun _ => rfl) m active atPC step

noncomputable def row4031ba : GateEffectSite :=
  effect_4011a0 0x4031ba, [0x4c, 0x89, 0xf7], 3, 123, 1198, Img.Fn.f_4011a0.b123, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4031ba 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4031ba 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031ba {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031ba) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031bd :=
  step_of_row row4031ba (next := 0x4031bd) (fun _ => rfl) m active atPC step

noncomputable def row4031c3 : GateEffectSite :=
  effect_4011a0 0x4031c3, [0x85, 0xc0], 2, 124, 1200, Img.Fn.f_4011a0.b124, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step 0x4031c3 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact 0x4031c3 0xc0 (by decide +kernel)) tsc pf))

theorem step4031c3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031c3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031c5 :=
  step_of_row row4031c3 (next := 0x4031c5) (fun _ => rfl) m active atPC step

noncomputable def row4031cb : GateEffectSite :=
  effect_4011a0 0x4031cb, [0x4c, 0x63, 0xa3, 0x9c, 0x30, 0x10, 0x00], 7, 125, 1202, Img.Fn.f_4011a0.b125, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x4031cb 0x4c (by decide +kernel) 4 (.base 3 (.d32 0x10309c)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data 0x4031cb 0x4c (by decide +kernel) 4 (.base 3 (.d32 0x10309c)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4031cb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031cb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031d2 :=
  step_of_row row4031cb (next := 0x4031d2) (fun _ => rfl) m active atPC step

noncomputable def row4031d2 : GateEffectSite :=
  effect_4011a0 0x4031d2, [0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00], 14, 125, 1203, Img.Fn.f_4011a0.b125, 2,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x4031d2 [0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x4031d2 [0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031d2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031d2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031e0 :=
  step_of_row row4031d2 (next := 0x4031e0) (fun _ => rfl) m active atPC step

noncomputable def row4031e0 : GateEffectSite :=
  effect_4011a0 0x4031e0, [0x4c, 0x89, 0xe7], 3, 126, 1204, Img.Fn.f_4011a0.b126, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4031e0 0x4c 0xe7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4031e0 0x4c 0xe7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031e0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031e0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031e3 :=
  step_of_row row4031e0 (next := 0x4031e3) (fun _ => rfl) m active atPC step

noncomputable def row4031e3 : GateEffectSite :=
  effect_4011a0 0x4031e3, [0x4c, 0x89, 0xf6], 3, 126, 1205, Img.Fn.f_4011a0.b126, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4031e3 0x4c 0xf6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4031e3 0x4c 0xf6 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031e3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031e3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031e6 :=
  step_of_row row4031e3 (next := 0x4031e6) (fun _ => rfl) m active atPC step

noncomputable def row4031e6 : GateEffectSite :=
  effect_4011a0 0x4031e6, [0x4c, 0x89, 0xfa], 3, 126, 1206, Img.Fn.f_4011a0.b126, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4031e6 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4031e6 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031e6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031e6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031e9 :=
  step_of_row row4031e6 (next := 0x4031e9) (fun _ => rfl) m active atPC step

noncomputable def row4031ee : GateEffectSite :=
  effect_4011a0 0x4031ee, [0x48, 0x83, 0xf8, 0xfc], 4, 127, 1208, Img.Fn.f_4011a0.b127, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x4031ee 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x4031ee 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031ee {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031ee) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031f2 :=
  step_of_row row4031ee (next := 0x4031f2) (fun _ => rfl) m active atPC step

noncomputable def row4031f4 : GateEffectSite :=
  effect_4011a0 0x4031f4, [0x48, 0x85, 0xc0], 3, 128, 1210, Img.Fn.f_4011a0.b128, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x4031f4 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x4031f4 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031f4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031f4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4031f7 :=
  step_of_row row4031f4 (next := 0x4031f7) (fun _ => rfl) m active atPC step

noncomputable def row4031fd : GateEffectSite :=
  effect_4011a0 0x4031fd, [0x49, 0x39, 0xc7], 3, 129, 1212, Img.Fn.f_4011a0.b129, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4031fd 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4031fd 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4031fd {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4031fd) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403200 :=
  step_of_row row4031fd (next := 0x403200) (fun _ => rfl) m active atPC step

noncomputable def row403206 : GateEffectSite :=
  effect_4011a0 0x403206, [0x49, 0x01, 0xc6], 3, 130, 1214, Img.Fn.f_4011a0.b130, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x403206 0x49 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x403206 0x49 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step403206 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403206) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403209 :=
  step_of_row row403206 (next := 0x403209) (fun _ => rfl) m active atPC step

noncomputable def row403209 : GateEffectSite :=
  effect_4011a0 0x403209, [0x49, 0x29, 0xc7], 3, 130, 1215, Img.Fn.f_4011a0.b130, 4,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x403209 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x403209 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step403209 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403209) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40320c :=
  step_of_row row403209 (next := 0x40320c) (fun _ => rfl) m active atPC step

noncomputable def row40320e : GateEffectSite :=
  effect_4011a0 0x40320e, [0x8b, 0x83, 0x98, 0x30, 0x10, 0x00], 6, 131, 1217, Img.Fn.f_4011a0.b131, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data 0x40320e 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data 0x40320e 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step40320e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40320e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403214 :=
  step_of_row row40320e (next := 0x403214) (fun _ => rfl) m active atPC step

noncomputable def row403214 : GateEffectSite :=
  effect_4011a0 0x403214, [0xff, 0xc0], 2, 132, 1218, Img.Fn.f_4011a0.b132, 1,
    (fun tsc pf => (StepEffectAt.of_model (inc_r32_effect_step 0x403214 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r32_effect_exact 0x403214 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step403214 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403214) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403216 :=
  step_of_row row403214 (next := 0x403216) (fun _ => rfl) m active atPC step

noncomputable def row403216 : GateEffectSite :=
  effect_4011a0 0x403216, [0x89, 0x83, 0x98, 0x30, 0x10, 0x00], 6, 132, 1219, Img.Fn.f_4011a0.b132, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data 0x403216 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data 0x403216 0 (.base 3 (.d32 0x103098)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step403216 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403216) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40321c :=
  step_of_row row403216 (next := 0x40321c) (fun _ => rfl) m active atPC step

noncomputable def row40321c : GateEffectSite :=
  effect_4011a0 0x40321c, [0x3d, 0xad, 0x1a, 0x00, 0x00], 5, 132, 1220, Img.Fn.f_4011a0.b132, 4,
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step 0x40321c 0x1aad) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact 0x40321c 0x1aad) tsc pf))

theorem step40321c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40321c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403221 :=
  step_of_row row40321c (next := 0x403221) (fun _ => rfl) m active atPC step

noncomputable def row403227 : GateEffectSite :=
  effect_4011a0 0x403227, [0xc6, 0x83, 0x60, 0x30, 0x00, 0x00, 0x00], 7, 133, 1222, Img.Fn.f_4011a0.b133, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403227 (.base 3 (.d32 0x3060)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403227 (.base 3 (.d32 0x3060)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403227 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403227) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40322e :=
  step_of_row row403227 (next := 0x40322e) (fun _ => rfl) m active atPC step

noncomputable def row40322e : GateEffectSite :=
  effect_4011a0 0x40322e, [0xc6, 0x83, 0x61, 0x30, 0x00, 0x00, 0x00], 7, 133, 1223, Img.Fn.f_4011a0.b133, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40322e (.base 3 (.d32 0x3061)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40322e (.base 3 (.d32 0x3061)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40322e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40322e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403235 :=
  step_of_row row40322e (next := 0x403235) (fun _ => rfl) m active atPC step

noncomputable def row403235 : GateEffectSite :=
  effect_4011a0 0x403235, [0xc6, 0x83, 0x62, 0x30, 0x00, 0x00, 0x00], 7, 133, 1224, Img.Fn.f_4011a0.b133, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403235 (.base 3 (.d32 0x3062)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403235 (.base 3 (.d32 0x3062)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403235 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403235) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40323c :=
  step_of_row row403235 (next := 0x40323c) (fun _ => rfl) m active atPC step

noncomputable def row40323c : GateEffectSite :=
  effect_4011a0 0x40323c, [0xc6, 0x83, 0x63, 0x30, 0x00, 0x00, 0x00], 7, 133, 1225, Img.Fn.f_4011a0.b133, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40323c (.base 3 (.d32 0x3063)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40323c (.base 3 (.d32 0x3063)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40323c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40323c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403243 :=
  step_of_row row40323c (next := 0x403243) (fun _ => rfl) m active atPC step

noncomputable def row403243 : GateEffectSite :=
  effect_4011a0 0x403243, [0xc6, 0x83, 0x64, 0x30, 0x00, 0x00, 0x00], 7, 133, 1226, Img.Fn.f_4011a0.b133, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403243 (.base 3 (.d32 0x3064)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403243 (.base 3 (.d32 0x3064)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403243 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403243) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40324a :=
  step_of_row row403243 (next := 0x40324a) (fun _ => rfl) m active atPC step

noncomputable def row40324a : GateEffectSite :=
  effect_4011a0 0x40324a, [0xc6, 0x83, 0x65, 0x30, 0x00, 0x00, 0x00], 7, 133, 1227, Img.Fn.f_4011a0.b133, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40324a (.base 3 (.d32 0x3065)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40324a (.base 3 (.d32 0x3065)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40324a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40324a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403251 :=
  step_of_row row40324a (next := 0x403251) (fun _ => rfl) m active atPC step

noncomputable def row403251 : GateEffectSite :=
  effect_4011a0 0x403251, [0xc6, 0x83, 0x66, 0x30, 0x00, 0x00, 0x00], 7, 133, 1228, Img.Fn.f_4011a0.b133, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403251 (.base 3 (.d32 0x3066)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403251 (.base 3 (.d32 0x3066)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403251 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403251) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403258 :=
  step_of_row row403251 (next := 0x403258) (fun _ => rfl) m active atPC step

noncomputable def row403258 : GateEffectSite :=
  effect_4011a0 0x403258, [0xc6, 0x83, 0x67, 0x30, 0x00, 0x00, 0x00], 7, 133, 1229, Img.Fn.f_4011a0.b133, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403258 (.base 3 (.d32 0x3067)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403258 (.base 3 (.d32 0x3067)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403258 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403258) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40325f :=
  step_of_row row403258 (next := 0x40325f) (fun _ => rfl) m active atPC step

noncomputable def row40325f : GateEffectSite :=
  effect_4011a0 0x40325f, [0xc6, 0x83, 0x68, 0x30, 0x00, 0x00, 0x00], 7, 133, 1230, Img.Fn.f_4011a0.b133, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40325f (.base 3 (.d32 0x3068)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40325f (.base 3 (.d32 0x3068)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40325f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40325f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403266 :=
  step_of_row row40325f (next := 0x403266) (fun _ => rfl) m active atPC step

noncomputable def row403266 : GateEffectSite :=
  effect_4011a0 0x403266, [0xc6, 0x83, 0x69, 0x30, 0x00, 0x00, 0x00], 7, 133, 1231, Img.Fn.f_4011a0.b133, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403266 (.base 3 (.d32 0x3069)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403266 (.base 3 (.d32 0x3069)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403266 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403266) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40326d :=
  step_of_row row403266 (next := 0x40326d) (fun _ => rfl) m active atPC step

noncomputable def row40326d : GateEffectSite :=
  effect_4011a0 0x40326d, [0xc6, 0x83, 0x6a, 0x30, 0x00, 0x00, 0x00], 7, 133, 1232, Img.Fn.f_4011a0.b133, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40326d (.base 3 (.d32 0x306a)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40326d (.base 3 (.d32 0x306a)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40326d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40326d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403274 :=
  step_of_row row40326d (next := 0x403274) (fun _ => rfl) m active atPC step

noncomputable def row403274 : GateEffectSite :=
  effect_4011a0 0x403274, [0xc6, 0x83, 0x6b, 0x30, 0x00, 0x00, 0x00], 7, 133, 1233, Img.Fn.f_4011a0.b133, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403274 (.base 3 (.d32 0x306b)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403274 (.base 3 (.d32 0x306b)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403274 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403274) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40327b :=
  step_of_row row403274 (next := 0x40327b) (fun _ => rfl) m active atPC step

noncomputable def row40327b : GateEffectSite :=
  effect_4011a0 0x40327b, [0xc6, 0x83, 0x6c, 0x30, 0x00, 0x00, 0x00], 7, 133, 1234, Img.Fn.f_4011a0.b133, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40327b (.base 3 (.d32 0x306c)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40327b (.base 3 (.d32 0x306c)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40327b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40327b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403282 :=
  step_of_row row40327b (next := 0x403282) (fun _ => rfl) m active atPC step

noncomputable def row403282 : GateEffectSite :=
  effect_4011a0 0x403282, [0xc6, 0x83, 0x6d, 0x30, 0x00, 0x00, 0x00], 7, 133, 1235, Img.Fn.f_4011a0.b133, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403282 (.base 3 (.d32 0x306d)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403282 (.base 3 (.d32 0x306d)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403282 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403282) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403289 :=
  step_of_row row403282 (next := 0x403289) (fun _ => rfl) m active atPC step

noncomputable def row403289 : GateEffectSite :=
  effect_4011a0 0x403289, [0xc6, 0x83, 0x6e, 0x30, 0x00, 0x00, 0x00], 7, 133, 1236, Img.Fn.f_4011a0.b133, 14,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403289 (.base 3 (.d32 0x306e)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403289 (.base 3 (.d32 0x306e)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403289 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403289) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403290 :=
  step_of_row row403289 (next := 0x403290) (fun _ => rfl) m active atPC step

noncomputable def row403290 : GateEffectSite :=
  effect_4011a0 0x403290, [0xc6, 0x83, 0x6f, 0x30, 0x00, 0x00, 0x00], 7, 133, 1237, Img.Fn.f_4011a0.b133, 15,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x403290 (.base 3 (.d32 0x306f)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x403290 (.base 3 (.d32 0x306f)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step403290 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403290) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403297 :=
  step_of_row row403290 (next := 0x403297) (fun _ => rfl) m active atPC step

noncomputable def row403297 : GateEffectSite :=
  effect_4011a0 0x403297, [0x48, 0x63, 0xbb, 0x9c, 0x30, 0x10, 0x00], 7, 133, 1238, Img.Fn.f_4011a0.b133, 17,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x403297 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x10309c)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data 0x403297 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x10309c)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step403297 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403297) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40329e :=
  step_of_row row403297 (next := 0x40329e) (fun _ => rfl) m active atPC step

noncomputable def row40329e : GateEffectSite :=
  effect_4011a0 0x40329e, [0xc7, 0x83, 0x9c, 0x30, 0x10, 0x00, 0xff, 0xff, 0xff, 0xff], 10, 133, 1239, Img.Fn.f_4011a0.b133, 18,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x40329e (.base 3 (.d32 0x10309c)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x40329e (.base 3 (.d32 0x10309c)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf))

theorem step40329e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40329e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4032a8 :=
  step_of_row row40329e (next := 0x4032a8) (fun _ => rfl) m active atPC step

noncomputable def row4032a8 : GateEffectSite :=
  effect_4011a0 0x4032a8, [0x48, 0x85, 0xff], 3, 133, 1240, Img.Fn.f_4011a0.b133, 20,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x4032a8 0x48 0xff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x4032a8 0x48 0xff (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4032a8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4032a8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4032ab :=
  step_of_row row4032a8 (next := 0x4032ab) (fun _ => rfl) m active atPC step

noncomputable def row4032b2 : GateEffectSite :=
  effect_4011a0 0x4032b2, [0x48, 0x85, 0xc0], 3, 135, 1243, Img.Fn.f_4011a0.b135, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x4032b2 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x4032b2 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4032b2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4032b2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4032b5 :=
  step_of_row row4032b2 (next := 0x4032b5) (fun _ => rfl) m active atPC step

noncomputable def row4032bb : GateEffectSite :=
  effect_4011a0 0x4032bb, [0xc6, 0x83, 0xa0, 0x30, 0x10, 0x00, 0x03], 7, 136, 1245, Img.Fn.f_4011a0.b136, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4032bb (.base 3 (.d32 0x1030a0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x3)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4032bb (.base 3 (.d32 0x1030a0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x3)) tsc pf))

theorem step4032bb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4032bb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4032c2 :=
  step_of_row row4032bb (next := 0x4032c2) (fun _ => rfl) m active atPC step

noncomputable def row405725 : GateEffectSite :=
  effect_4011a0 0x405725, [0xba, 0x10, 0x00, 0x10, 0x00], 5, 282, 2696, Img.Fn.f_4011a0.b282, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x405725 0xba (by decide +kernel) 0x100010) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x405725 0xba (by decide +kernel) 0x100010) tsc pf))

theorem step405725 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405725) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40572a :=
  step_of_row row405725 (next := 0x40572a) (fun _ => rfl) m active atPC step

noncomputable def row40572a : GateEffectSite :=
  effect_4011a0 0x40572a, [0x31, 0xff], 2, 282, 2697, Img.Fn.f_4011a0.b282, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x40572a 0xff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x40572a 0xff (by decide +kernel)) tsc pf))

theorem step40572a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40572a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40572c :=
  step_of_row row40572a (next := 0x40572c) (fun _ => rfl) m active atPC step

noncomputable def row40572c : GateEffectSite :=
  effect_4011a0 0x40572c, [0x48, 0x89, 0xce], 3, 282, 2698, Img.Fn.f_4011a0.b282, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40572c 0x48 0xce (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40572c 0x48 0xce (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40572c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40572c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40572f :=
  step_of_row row40572c (next := 0x40572f) (fun _ => rfl) m active atPC step

noncomputable def row405d9a : GateEffectSite :=
  effect_4011a0 0x405d9a, [0xbe, 0x00, 0x01, 0x00, 0x00], 5, 314, 2976, Img.Fn.f_4011a0.b314, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x405d9a 0xbe (by decide +kernel) 0x100) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x405d9a 0xbe (by decide +kernel) 0x100) tsc pf))

theorem step405d9a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405d9a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405d9f :=
  step_of_row row405d9a (next := 0x405d9f) (fun _ => rfl) m active atPC step

noncomputable def row405d9f : GateEffectSite :=
  effect_4011a0 0x405d9f, [0x31, 0xff], 2, 314, 2977, Img.Fn.f_4011a0.b314, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x405d9f 0xff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x405d9f 0xff (by decide +kernel)) tsc pf))

theorem step405d9f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405d9f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405da1 :=
  step_of_row row405d9f (next := 0x405da1) (fun _ => rfl) m active atPC step

noncomputable def row405da1 : GateEffectSite :=
  effect_4011a0 0x405da1, [0x4c, 0x89, 0xfa], 3, 314, 2978, Img.Fn.f_4011a0.b314, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x405da1 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x405da1 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step405da1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405da1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405da4 :=
  step_of_row row405da1 (next := 0x405da4) (fun _ => rfl) m active atPC step

def straightList : List (BitVec 64 × BitVec 64) :=
  [(0x40133a, 0x401341), (0x401347, 0x40134d), (0x40134d, 0x401350), (0x401350, 0x40135b), (0x40135b, 0x401363), (0x401363, 0x401367),
   (0x40136d, 0x401374), (0x401374, 0x40137b), (0x40137b, 0x401383), (0x401383, 0x401386), (0x401386, 0x40138b), (0x40138b, 0x401392),
   (0x401392, 0x401395), (0x401395, 0x401398), (0x40139d, 0x4013a0), (0x4013a0, 0x4013a2), (0x4013a8, 0x4013ab), (0x4013ab, 0x4013ae),
   (0x4013ae, 0x4013b2), (0x4013b4, 0x4013b7), (0x4013b7, 0x4013c0), (0x4013c0, 0x4013c3), (0x4013c3, 0x4013c6), (0x4013c6, 0x4013c9),
   (0x4013cb, 0x4013ce), (0x4013ce, 0x4013d0), (0x4013d0, 0x4013d3), (0x4013d3, 0x4013d7), (0x4013d7, 0x4013db), (0x4013db, 0x4013df),
   (0x4013df, 0x4013e3), (0x4013e3, 0x4013e7), (0x4013e7, 0x4013eb), (0x4013eb, 0x4013ef), (0x4013ef, 0x4013f3), (0x4013f3, 0x4013f6),
   (0x402bd8, 0x402bda), (0x403111, 0x403115), (0x403115, 0x40311b), (0x40311b, 0x40311d), (0x40311f, 0x403122), (0x40312d, 0x403135),
   (0x403135, 0x40313a), (0x40313a, 0x40313c), (0x40313c, 0x40313f), (0x403145, 0x40314f), (0x40314f, 0x403157), (0x403157, 0x403161),
   (0x403161, 0x403169), (0x403169, 0x403173), (0x403173, 0x40317b), (0x40317b, 0x403185), (0x403185, 0x40318d), (0x40318d, 0x403198),
   (0x403198, 0x4031a0), (0x4031a0, 0x4031a7), (0x4031ad, 0x4031b5), (0x4031b5, 0x4031ba), (0x4031ba, 0x4031bd), (0x4031c3, 0x4031c5),
   (0x4031cb, 0x4031d2), (0x4031d2, 0x4031e0), (0x4031e0, 0x4031e3), (0x4031e3, 0x4031e6), (0x4031e6, 0x4031e9), (0x4031ee, 0x4031f2),
   (0x4031f4, 0x4031f7), (0x4031fd, 0x403200), (0x403206, 0x403209), (0x403209, 0x40320c), (0x40320e, 0x403214), (0x403214, 0x403216),
   (0x403216, 0x40321c), (0x40321c, 0x403221), (0x403227, 0x40322e), (0x40322e, 0x403235), (0x403235, 0x40323c), (0x40323c, 0x403243),
   (0x403243, 0x40324a), (0x40324a, 0x403251), (0x403251, 0x403258), (0x403258, 0x40325f), (0x40325f, 0x403266), (0x403266, 0x40326d),
   (0x40326d, 0x403274), (0x403274, 0x40327b), (0x40327b, 0x403282), (0x403282, 0x403289), (0x403289, 0x403290), (0x403290, 0x403297),
   (0x403297, 0x40329e), (0x40329e, 0x4032a8), (0x4032a8, 0x4032ab), (0x4032b2, 0x4032b5), (0x4032bb, 0x4032c2), (0x405725, 0x40572a),
   (0x40572a, 0x40572c), (0x40572c, 0x40572f), (0x405d9a, 0x405d9f), (0x405d9f, 0x405da1), (0x405da1, 0x405da4)]

set_option maxRecDepth 16384 in
theorem straight_step {pc next : BitVec 64} (mem : (pc, next) ∈ straightList)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = next := by
  simp only [straightList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact step40133a m active atPC step
  · exact step401347 m active atPC step
  · exact step40134d m active atPC step
  · exact step401350 m active atPC step
  · exact step40135b m active atPC step
  · exact step401363 m active atPC step
  · exact step40136d m active atPC step
  · exact step401374 m active atPC step
  · exact step40137b m active atPC step
  · exact step401383 m active atPC step
  · exact step401386 m active atPC step
  · exact step40138b m active atPC step
  · exact step401392 m active atPC step
  · exact step401395 m active atPC step
  · exact step40139d m active atPC step
  · exact step4013a0 m active atPC step
  · exact step4013a8 m active atPC step
  · exact step4013ab m active atPC step
  · exact step4013ae m active atPC step
  · exact step4013b4 m active atPC step
  · exact step4013b7 m active atPC step
  · exact step4013c0 m active atPC step
  · exact step4013c3 m active atPC step
  · exact step4013c6 m active atPC step
  · exact step4013cb m active atPC step
  · exact step4013ce m active atPC step
  · exact step4013d0 m active atPC step
  · exact step4013d3 m active atPC step
  · exact step4013d7 m active atPC step
  · exact step4013db m active atPC step
  · exact step4013df m active atPC step
  · exact step4013e3 m active atPC step
  · exact step4013e7 m active atPC step
  · exact step4013eb m active atPC step
  · exact step4013ef m active atPC step
  · exact step4013f3 m active atPC step
  · exact step402bd8 m active atPC step
  · exact step403111 m active atPC step
  · exact step403115 m active atPC step
  · exact step40311b m active atPC step
  · exact step40311f m active atPC step
  · exact step40312d m active atPC step
  · exact step403135 m active atPC step
  · exact step40313a m active atPC step
  · exact step40313c m active atPC step
  · exact step403145 m active atPC step
  · exact step40314f m active atPC step
  · exact step403157 m active atPC step
  · exact step403161 m active atPC step
  · exact step403169 m active atPC step
  · exact step403173 m active atPC step
  · exact step40317b m active atPC step
  · exact step403185 m active atPC step
  · exact step40318d m active atPC step
  · exact step403198 m active atPC step
  · exact step4031a0 m active atPC step
  · exact step4031ad m active atPC step
  · exact step4031b5 m active atPC step
  · exact step4031ba m active atPC step
  · exact step4031c3 m active atPC step
  · exact step4031cb m active atPC step
  · exact step4031d2 m active atPC step
  · exact step4031e0 m active atPC step
  · exact step4031e3 m active atPC step
  · exact step4031e6 m active atPC step
  · exact step4031ee m active atPC step
  · exact step4031f4 m active atPC step
  · exact step4031fd m active atPC step
  · exact step403206 m active atPC step
  · exact step403209 m active atPC step
  · exact step40320e m active atPC step
  · exact step403214 m active atPC step
  · exact step403216 m active atPC step
  · exact step40321c m active atPC step
  · exact step403227 m active atPC step
  · exact step40322e m active atPC step
  · exact step403235 m active atPC step
  · exact step40323c m active atPC step
  · exact step403243 m active atPC step
  · exact step40324a m active atPC step
  · exact step403251 m active atPC step
  · exact step403258 m active atPC step
  · exact step40325f m active atPC step
  · exact step403266 m active atPC step
  · exact step40326d m active atPC step
  · exact step403274 m active atPC step
  · exact step40327b m active atPC step
  · exact step403282 m active atPC step
  · exact step403289 m active atPC step
  · exact step403290 m active atPC step
  · exact step403297 m active atPC step
  · exact step40329e m active atPC step
  · exact step4032a8 m active atPC step
  · exact step4032b2 m active atPC step
  · exact step4032bb m active atPC step
  · exact step405725 m active atPC step
  · exact step40572a m active atPC step
  · exact step40572c m active atPC step
  · exact step405d9a m active atPC step
  · exact step405d9f m active atPC step
  · exact step405da1 m active atPC step

end ProvableZdr.Gate.Proof.Receive.WeightsRowsB
