import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Img.Fn.f_400014
import ProvableZdr.Gate.Img.Fn.f_400047
import ProvableZdr.Gate.Img.Fn.f_4003f0
import ProvableZdr.Gate.Img.Fn.f_400980
import ProvableZdr.Gate.Img.Fn.f_4011a0
import ProvableZdr.Gate.Img.Fn.f_405e30
import ProvableZdr.Gate.Img.Fn.f_405e40

/-! Certified straight-line `GateEffectSite` rows for the REQ/END region (0x400e89..exits)
plus the 3-instruction tag check prelude (0x400e7a..0x400e80). -/

namespace ProvableZdr.Gate.Proof.Receive.ReqEndRows
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup

local macro "effect_400014 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400014.fn,Img.place_f_400014⟩,$blk,$idx,($body Img.place_f_400014)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_400047 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400047.fn,Img.place_f_400047⟩,$blk,$idx,($body Img.place_f_400047)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_4003f0 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4003f0.fn,Img.place_f_4003f0⟩,$blk,$idx,($body Img.place_f_4003f0)⟩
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

local macro "effect_4011a0 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,$blk,$idx,($body Img.place_f_4011a0)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_405e30 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_405e30.fn,Img.place_f_405e30⟩,$blk,$idx,($body Img.place_f_405e30)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

local macro "effect_405e40 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_405e40.fn,Img.place_f_405e40⟩,$blk,$idx,($body Img.place_f_405e40)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

/-- One straight-line certified row step advances RIP to `next` and keeps PID 1 selected. -/
theorem step_of_row (row : GateEffectSite) {next : BitVec 64}
    (rip : ∀ st, (row.effect st).rip = next)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = next := by
  obtain ⟨holds, ext⟩ := row.step m active atPC step
  refine ⟨?_, holds.rip.trans (rip _)⟩
  obtain ⟨cur, user⟩ := active
  exact ⟨by rw [ext]; exact cur, by rw [ext]; exact user⟩

noncomputable def row400014 : GateEffectSite :=
  effect_400014 0x400014, [0x41, 0x54], 2, 0, 0, Img.Fn.f_400014.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x400014 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x400014 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step400014 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400014) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400016 :=
  step_of_row row400014 (next := 0x400016) (fun _ => rfl) m active atPC step

noncomputable def row400016 : GateEffectSite :=
  effect_400014 0x400016, [0x49, 0x89, 0xe4], 3, 0, 1, Img.Fn.f_400014.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400016 0x49 0xe4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400016 0x49 0xe4 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400016 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400016) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400019 :=
  step_of_row row400016 (next := 0x400019) (fun _ => rfl) m active atPC step

noncomputable def row400019 : GateEffectSite :=
  effect_400014 0x400019, [0x48, 0x8d, 0x25, 0xe0, 0x7f, 0x04, 0x00], 7, 0, 2, Img.Fn.f_400014.b0, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400019 0x48 (by decide +kernel) 4 (.rip (Img.place_f_400014.rel32 Img.Fn.f_400014.code 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400019 0x48 (by decide +kernel) 4 (.rip (Img.place_f_400014.rel32 Img.Fn.f_400014.code 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400019 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400019) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400020 :=
  step_of_row row400019 (next := 0x400020) (fun _ => rfl) m active atPC step

noncomputable def row400025 : GateEffectSite :=
  effect_400014 0x400025, [0x4c, 0x89, 0xe4], 3, 1, 4, Img.Fn.f_400014.b1, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400025 0x4c 0xe4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400025 0x4c 0xe4 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400025 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400025) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400028 :=
  step_of_row row400025 (next := 0x400028) (fun _ => rfl) m active atPC step

noncomputable def row400028 : GateEffectSite :=
  effect_400014 0x400028, [0x41, 0x5c], 2, 1, 5, Img.Fn.f_400014.b1, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x400028 0x41 0x5c (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x400028 0x41 0x5c (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step400028 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400028) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40002a :=
  step_of_row row400028 (next := 0x40002a) (fun _ => rfl) m active atPC step

noncomputable def row40002a : GateEffectSite :=
  effect_400014 0x40002a, [0x49, 0x89, 0xc3], 3, 1, 6, Img.Fn.f_400014.b1, 6,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40002a 0x49 0xc3 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40002a 0x49 0xc3 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40002a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40002a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40002d :=
  step_of_row row40002a (next := 0x40002d) (fun _ => rfl) m active atPC step

noncomputable def row40002d : GateEffectSite :=
  effect_400014 0x40002d, [0x48, 0x8d, 0x3d, 0xcc, 0x7f, 0x00, 0x00], 7, 1, 7, Img.Fn.f_400014.b1, 8,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40002d 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400014.rel32 Img.Fn.f_400014.code 2)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40002d 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400014.rel32 Img.Fn.f_400014.code 2)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40002d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40002d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400034 :=
  step_of_row row40002d (next := 0x400034) (fun _ => rfl) m active atPC step

noncomputable def row400034 : GateEffectSite :=
  effect_400014 0x400034, [0xb9, 0x00, 0x80, 0x00, 0x00], 5, 1, 8, Img.Fn.f_400014.b1, 10,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400034 0xb9 (by decide +kernel) 0x8000) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400034 0xb9 (by decide +kernel) 0x8000) tsc pf))

theorem step400034 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400034) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400039 :=
  step_of_row row400034 (next := 0x400039) (fun _ => rfl) m active atPC step

noncomputable def row400039 : GateEffectSite :=
  effect_400014 0x400039, [0x31, 0xc0], 2, 1, 9, Img.Fn.f_400014.b1, 12,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400039 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400039 0xc0 (by decide +kernel)) tsc pf))

theorem step400039 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400039) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40003b :=
  step_of_row row400039 (next := 0x40003b) (fun _ => rfl) m active atPC step

noncomputable def row400043 : GateEffectSite :=
  effect_400014 0x400043, [0x4c, 0x89, 0xd8], 3, 4, 12, Img.Fn.f_400014.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400043 0x4c 0xd8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400043 0x4c 0xd8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400043 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400043) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400046 :=
  step_of_row row400043 (next := 0x400046) (fun _ => rfl) m active atPC step

noncomputable def row400047 : GateEffectSite :=
  effect_400047 0x400047, [0x31, 0xc0], 2, 0, 0, Img.Fn.f_400047.b0, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400047 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400047 0xc0 (by decide +kernel)) tsc pf))

theorem step400047 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400047) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400049 :=
  step_of_row row400047 (next := 0x400049) (fun _ => rfl) m active atPC step

noncomputable def row400049 : GateEffectSite :=
  effect_400047 0x400049, [0x48, 0x8d, 0x3d, 0xb0, 0xff, 0xef, 0xff], 7, 0, 1, Img.Fn.f_400047.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400049 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400049 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400049 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400049) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400050 :=
  step_of_row row400049 (next := 0x400050) (fun _ => rfl) m active atPC step

noncomputable def row400050 : GateEffectSite :=
  effect_400047 0x400050, [0x48, 0x8d, 0x0d, 0xa9, 0x0f, 0xf1, 0xff], 7, 0, 2, Img.Fn.f_400047.b0, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400050 0x48 (by decide +kernel) 1 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400050 0x48 (by decide +kernel) 1 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400050 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400050) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400057 :=
  step_of_row row400050 (next := 0x400057) (fun _ => rfl) m active atPC step

noncomputable def row400057 : GateEffectSite :=
  effect_400047 0x400057, [0x48, 0x29, 0xf9], 3, 0, 3, Img.Fn.f_400047.b0, 7,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x400057 0x48 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x400057 0x48 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400057 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400057) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40005a :=
  step_of_row row400057 (next := 0x40005a) (fun _ => rfl) m active atPC step

noncomputable def row40005c : GateEffectSite :=
  effect_400047 0x40005c, [0x48, 0x8d, 0x3d, 0x9d, 0xff, 0xbf, 0x21], 7, 2, 5, Img.Fn.f_400047.b2, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40005c 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 2)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40005c 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 2)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40005c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40005c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400063 :=
  step_of_row row40005c (next := 0x400063) (fun _ => rfl) m active atPC step

noncomputable def row400063 : GateEffectSite :=
  effect_400047 0x400063, [0x48, 0x8d, 0x0d, 0x96, 0x0f, 0xc0, 0x21], 7, 2, 6, Img.Fn.f_400047.b2, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400063 0x48 (by decide +kernel) 1 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 3)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400063 0x48 (by decide +kernel) 1 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 3)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400063 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400063) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40006a :=
  step_of_row row400063 (next := 0x40006a) (fun _ => rfl) m active atPC step

noncomputable def row40006a : GateEffectSite :=
  effect_400047 0x40006a, [0x48, 0x29, 0xf9], 3, 2, 7, Img.Fn.f_400047.b2, 5,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x40006a 0x48 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x40006a 0x48 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40006a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40006a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40006d :=
  step_of_row row40006a (next := 0x40006d) (fun _ => rfl) m active atPC step

noncomputable def row40006f : GateEffectSite :=
  effect_400047 0x40006f, [0x48, 0x8d, 0x3d, 0x8a, 0xff, 0xbf, 0x31], 7, 4, 9, Img.Fn.f_400047.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40006f 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 4)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40006f 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 4)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40006f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40006f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400076 :=
  step_of_row row40006f (next := 0x400076) (fun _ => rfl) m active atPC step

noncomputable def row400076 : GateEffectSite :=
  effect_400047 0x400076, [0x48, 0x8d, 0x0d, 0x83, 0x0f, 0xc0, 0x31], 7, 4, 10, Img.Fn.f_400047.b4, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400076 0x48 (by decide +kernel) 1 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 5)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400076 0x48 (by decide +kernel) 1 (.rip (Img.place_f_400047.rel32 Img.Fn.f_400047.code 5)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400076 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400076) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40007d :=
  step_of_row row400076 (next := 0x40007d) (fun _ => rfl) m active atPC step

noncomputable def row40007d : GateEffectSite :=
  effect_400047 0x40007d, [0x48, 0x29, 0xf9], 3, 4, 11, Img.Fn.f_400047.b4, 5,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x40007d 0x48 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x40007d 0x48 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40007d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40007d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400080 :=
  step_of_row row40007d (next := 0x400080) (fun _ => rfl) m active atPC step

noncomputable def row4003f0 : GateEffectSite :=
  effect_4003f0 0x4003f0, [0x50], 1, 0, 0, Img.Fn.f_4003f0.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x4003f0 0x50 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x4003f0 0x50 (by decide +kernel))) tsc pf))

theorem step4003f0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4003f0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4003f1 :=
  step_of_row row4003f0 (next := 0x4003f1) (fun _ => rfl) m active atPC step

noncomputable def row4009a6 : GateEffectSite :=
  effect_400980 0x4009a6, [0x48, 0x83, 0xc4, 0x28], 4, 4, 14, Img.Fn.f_400980.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4009a6 0x48 0xc4 0x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4009a6 0x48 0xc4 0x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4009a6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009a6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009aa :=
  step_of_row row4009a6 (next := 0x4009aa) (fun _ => rfl) m active atPC step

noncomputable def row4009aa : GateEffectSite :=
  effect_400980 0x4009aa, [0x5b], 1, 4, 15, Img.Fn.f_400980.b4, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4009aa 0x5b (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4009aa 0x5b (by decide +kernel))) tsc pf))

theorem step4009aa {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009aa) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009ab :=
  step_of_row row4009aa (next := 0x4009ab) (fun _ => rfl) m active atPC step

noncomputable def row4009ab : GateEffectSite :=
  effect_400980 0x4009ab, [0x41, 0x5c], 2, 4, 16, Img.Fn.f_400980.b4, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009ab 0x41 0x5c (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009ab 0x41 0x5c (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4009ab {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009ab) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009ad :=
  step_of_row row4009ab (next := 0x4009ad) (fun _ => rfl) m active atPC step

noncomputable def row4009ad : GateEffectSite :=
  effect_400980 0x4009ad, [0x41, 0x5d], 2, 4, 17, Img.Fn.f_400980.b4, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009ad 0x41 0x5d (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009ad 0x41 0x5d (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4009ad {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009ad) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009af :=
  step_of_row row4009ad (next := 0x4009af) (fun _ => rfl) m active atPC step

noncomputable def row4009af : GateEffectSite :=
  effect_400980 0x4009af, [0x41, 0x5e], 2, 4, 18, Img.Fn.f_400980.b4, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009af 0x41 0x5e (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009af 0x41 0x5e (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4009af {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009af) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009b1 :=
  step_of_row row4009af (next := 0x4009b1) (fun _ => rfl) m active atPC step

noncomputable def row4009b1 : GateEffectSite :=
  effect_400980 0x4009b1, [0x41, 0x5f], 2, 4, 19, Img.Fn.f_400980.b4, 16,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009b1 0x41 0x5f (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009b1 0x41 0x5f (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4009b1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009b1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009b3 :=
  step_of_row row4009b1 (next := 0x4009b3) (fun _ => rfl) m active atPC step

noncomputable def row4009b3 : GateEffectSite :=
  effect_400980 0x4009b3, [0x5d], 1, 4, 20, Img.Fn.f_400980.b4, 19,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4009b3 0x5d (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4009b3 0x5d (by decide +kernel))) tsc pf))

theorem step4009b3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009b3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4009b4 :=
  step_of_row row4009b3 (next := 0x4009b4) (fun _ => rfl) m active atPC step

noncomputable def row400e7a : GateEffectSite :=
  effect_400980 0x400e7a, [0x44, 0x89, 0xe0], 3, 95, 267, Img.Fn.f_400980.b95, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x400e7a 0x44 0xe0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x400e7a 0x44 0xe0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e7d : GateEffectSite :=
  effect_400980 0x400e7d, [0x83, 0xc8, 0x04], 3, 95, 268, Img.Fn.f_400980.b95, 3,
    (fun tsc pf => (StepEffectAt.of_model (or_r32_imm8_effect_step 0x400e7d 0xc8 0x4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (or_r32_imm8_effect_exact 0x400e7d 0xc8 0x4 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e80 : GateEffectSite :=
  effect_400980 0x400e80, [0x83, 0xf8, 0x06], 3, 95, 269, Img.Fn.f_400980.b95, 5,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x400e80 0xf8 0x6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x400e80 0xf8 0x6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e89 : GateEffectSite :=
  effect_400980 0x400e89, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 96, 271, Img.Fn.f_400980.b96, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400e89 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400e89 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

theorem step400e89 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e89) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e90 :=
  step_of_row row400e89 (next := 0x400e90) (fun _ => rfl) m active atPC step

noncomputable def row400e90 : GateEffectSite :=
  effect_400980 0x400e90, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 96, 272, Img.Fn.f_400980.b96, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400e90 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400e90 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

theorem step400e90 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e90) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e97 :=
  step_of_row row400e90 (next := 0x400e97) (fun _ => rfl) m active atPC step

noncomputable def row400e97 : GateEffectSite :=
  effect_400980 0x400e97, [0x44, 0x89, 0xe2], 3, 96, 273, Img.Fn.f_400980.b96, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x400e97 0x44 0xe2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x400e97 0x44 0xe2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400e97 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e97) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e9a :=
  step_of_row row400e97 (next := 0x400e9a) (fun _ => rfl) m active atPC step

noncomputable def row400e9a : GateEffectSite :=
  effect_400980 0x400e9a, [0x4c, 0x89, 0xf1], 3, 96, 274, Img.Fn.f_400980.b96, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400e9a 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400e9a 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400e9a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400e9a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400e9d :=
  step_of_row row400e9a (next := 0x400e9d) (fun _ => rfl) m active atPC step

noncomputable def row400ea2 : GateEffectSite :=
  effect_400980 0x400ea2, [0x48, 0x85, 0xc0], 3, 97, 276, Img.Fn.f_400980.b97, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400ea2 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400ea2 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400ea2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400ea2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400ea5 :=
  step_of_row row400ea2 (next := 0x400ea5) (fun _ => rfl) m active atPC step

noncomputable def row400eab : GateEffectSite :=
  effect_400980 0x400eab, [0x41, 0x83, 0xfc, 0x06], 4, 98, 278, Img.Fn.f_400980.b98, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400eab 0x41 0xfc 0x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400eab 0x41 0xfc 0x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step400eab {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400eab) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x400eaf :=
  step_of_row row400eab (next := 0x400eaf) (fun _ => rfl) m active atPC step

noncomputable def row401005 : GateEffectSite :=
  effect_400980 0x401005, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 122, 353, Img.Fn.f_400980.b122, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x401005 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x401005 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401005 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401005) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40100a :=
  step_of_row row401005 (next := 0x40100a) (fun _ => rfl) m active atPC step

noncomputable def row40100c : GateEffectSite :=
  effect_400980 0x40100c, [0x4c, 0x89, 0xf1], 3, 123, 355, Img.Fn.f_400980.b123, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40100c 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40100c 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40100c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40100c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40100f :=
  step_of_row row40100c (next := 0x40100f) (fun _ => rfl) m active atPC step

noncomputable def row40100f : GateEffectSite :=
  effect_400980 0x40100f, [0x48, 0xc7, 0xc0, 0xc0, 0x10, 0x45, 0x00], 7, 123, 356, Img.Fn.f_400980.b123, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x40100f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x40100f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

theorem step40100f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40100f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401016 :=
  step_of_row row40100f (next := 0x401016) (fun _ => rfl) m active atPC step

noncomputable def row401016 : GateEffectSite :=
  effect_400980 0x401016, [0x48, 0x83, 0xe1, 0x07], 4, 123, 357, Img.Fn.f_400980.b123, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x401016 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x401016 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401016 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401016) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40101a :=
  step_of_row row401016 (next := 0x40101a) (fun _ => rfl) m active atPC step

noncomputable def row40101c : GateEffectSite :=
  effect_400980 0x40101c, [0xc6, 0x00, 0x00], 3, 124, 359, Img.Fn.f_400980.b124, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40101c (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40101c (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40101c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40101c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40101f :=
  step_of_row row40101c (next := 0x40101f) (fun _ => rfl) m active atPC step

noncomputable def row40101f : GateEffectSite :=
  effect_400980 0x40101f, [0x48, 0xff, 0xc0], 3, 124, 360, Img.Fn.f_400980.b124, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x40101f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x40101f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40101f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40101f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401022 :=
  step_of_row row40101f (next := 0x401022) (fun _ => rfl) m active atPC step

noncomputable def row401022 : GateEffectSite :=
  effect_400980 0x401022, [0x48, 0xff, 0xc9], 3, 124, 361, Img.Fn.f_400980.b124, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x401022 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x401022 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401022 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401022) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401025 :=
  step_of_row row401022 (next := 0x401025) (fun _ => rfl) m active atPC step

noncomputable def row401027 : GateEffectSite :=
  effect_400980 0x401027, [0x41, 0x83, 0xfe, 0x08], 4, 125, 363, Img.Fn.f_400980.b125, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x401027 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x401027 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401027 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401027) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40102b :=
  step_of_row row401027 (next := 0x40102b) (fun _ => rfl) m active atPC step

noncomputable def row40102d : GateEffectSite :=
  effect_400980 0x40102d, [0x49, 0x8d, 0x8e, 0xc0, 0x10, 0x45, 0x00], 7, 126, 365, Img.Fn.f_400980.b126, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40102d 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40102d 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40102d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40102d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401034 :=
  step_of_row row40102d (next := 0x401034) (fun _ => rfl) m active atPC step

noncomputable def row401034 : GateEffectSite :=
  effect_400980 0x401034, [0xc6, 0x00, 0x00], 3, 127, 366, Img.Fn.f_400980.b127, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401034 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401034 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401034 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401034) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401037 :=
  step_of_row row401034 (next := 0x401037) (fun _ => rfl) m active atPC step

noncomputable def row401037 : GateEffectSite :=
  effect_400980 0x401037, [0xc6, 0x40, 0x01, 0x00], 4, 127, 367, Img.Fn.f_400980.b127, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401037 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401037 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401037 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401037) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40103b :=
  step_of_row row401037 (next := 0x40103b) (fun _ => rfl) m active atPC step

noncomputable def row40103b : GateEffectSite :=
  effect_400980 0x40103b, [0xc6, 0x40, 0x02, 0x00], 4, 127, 368, Img.Fn.f_400980.b127, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40103b (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40103b (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40103b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40103b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40103f :=
  step_of_row row40103b (next := 0x40103f) (fun _ => rfl) m active atPC step

noncomputable def row40103f : GateEffectSite :=
  effect_400980 0x40103f, [0xc6, 0x40, 0x03, 0x00], 4, 127, 369, Img.Fn.f_400980.b127, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40103f (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40103f (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40103f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40103f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401043 :=
  step_of_row row40103f (next := 0x401043) (fun _ => rfl) m active atPC step

noncomputable def row401043 : GateEffectSite :=
  effect_400980 0x401043, [0xc6, 0x40, 0x04, 0x00], 4, 127, 370, Img.Fn.f_400980.b127, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401043 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401043 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401043 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401043) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401047 :=
  step_of_row row401043 (next := 0x401047) (fun _ => rfl) m active atPC step

noncomputable def row401047 : GateEffectSite :=
  effect_400980 0x401047, [0xc6, 0x40, 0x05, 0x00], 4, 127, 371, Img.Fn.f_400980.b127, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401047 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401047 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401047 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401047) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40104b :=
  step_of_row row401047 (next := 0x40104b) (fun _ => rfl) m active atPC step

noncomputable def row40104b : GateEffectSite :=
  effect_400980 0x40104b, [0xc6, 0x40, 0x06, 0x00], 4, 127, 372, Img.Fn.f_400980.b127, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40104b (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40104b (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40104b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40104b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40104f :=
  step_of_row row40104b (next := 0x40104f) (fun _ => rfl) m active atPC step

noncomputable def row40104f : GateEffectSite :=
  effect_400980 0x40104f, [0xc6, 0x40, 0x07, 0x00], 4, 127, 373, Img.Fn.f_400980.b127, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40104f (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40104f (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40104f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40104f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401053 :=
  step_of_row row40104f (next := 0x401053) (fun _ => rfl) m active atPC step

noncomputable def row401053 : GateEffectSite :=
  effect_400980 0x401053, [0x48, 0x83, 0xc0, 0x08], 4, 127, 374, Img.Fn.f_400980.b127, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x401053 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x401053 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401053 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401053) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401057 :=
  step_of_row row401053 (next := 0x401057) (fun _ => rfl) m active atPC step

noncomputable def row401057 : GateEffectSite :=
  effect_400980 0x401057, [0x48, 0x39, 0xc8], 3, 127, 375, Img.Fn.f_400980.b127, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x401057 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x401057 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401057 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401057) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40105a :=
  step_of_row row401057 (next := 0x40105a) (fun _ => rfl) m active atPC step

noncomputable def row4011a0 : GateEffectSite :=
  effect_4011a0 0x4011a0, [0x55], 1, 0, 0, Img.Fn.f_4011a0.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x4011a0 0x55 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x4011a0 0x55 (by decide +kernel))) tsc pf))

theorem step4011a0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011a0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011a1 :=
  step_of_row row4011a0 (next := 0x4011a1) (fun _ => rfl) m active atPC step

noncomputable def row4011a1 : GateEffectSite :=
  effect_4011a0 0x4011a1, [0x41, 0x57], 2, 0, 1, Img.Fn.f_4011a0.b0, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x4011a1 0x41 0x57 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x4011a1 0x41 0x57 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011a1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011a1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011a3 :=
  step_of_row row4011a1 (next := 0x4011a3) (fun _ => rfl) m active atPC step

noncomputable def row4011a3 : GateEffectSite :=
  effect_4011a0 0x4011a3, [0x41, 0x56], 2, 0, 2, Img.Fn.f_4011a0.b0, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x4011a3 0x41 0x56 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x4011a3 0x41 0x56 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011a3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011a3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011a5 :=
  step_of_row row4011a3 (next := 0x4011a5) (fun _ => rfl) m active atPC step

noncomputable def row4011a5 : GateEffectSite :=
  effect_4011a0 0x4011a5, [0x41, 0x55], 2, 0, 3, Img.Fn.f_4011a0.b0, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x4011a5 0x41 0x55 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x4011a5 0x41 0x55 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011a5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011a5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011a7 :=
  step_of_row row4011a5 (next := 0x4011a7) (fun _ => rfl) m active atPC step

noncomputable def row4011a7 : GateEffectSite :=
  effect_4011a0 0x4011a7, [0x41, 0x54], 2, 0, 4, Img.Fn.f_4011a0.b0, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x4011a7 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x4011a7 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011a7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011a7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011a9 :=
  step_of_row row4011a7 (next := 0x4011a9) (fun _ => rfl) m active atPC step

noncomputable def row4011a9 : GateEffectSite :=
  effect_4011a0 0x4011a9, [0x53], 1, 0, 5, Img.Fn.f_4011a0.b0, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x4011a9 0x53 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x4011a9 0x53 (by decide +kernel))) tsc pf))

theorem step4011a9 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011a9) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011aa :=
  step_of_row row4011a9 (next := 0x4011aa) (fun _ => rfl) m active atPC step

noncomputable def row4011aa : GateEffectSite :=
  effect_4011a0 0x4011aa, [0x48, 0x81, 0xec, 0xf8, 0x05, 0x00, 0x00], 7, 0, 6, Img.Fn.f_4011a0.b0, 13,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm32_effect_step 0x4011aa 0x48 0xec 0x5f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm32_effect_exact 0x4011aa 0x48 0xec 0x5f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011aa {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011aa) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011b1 :=
  step_of_row row4011aa (next := 0x4011b1) (fun _ => rfl) m active atPC step

noncomputable def row4011b1 : GateEffectSite :=
  effect_4011a0 0x4011b1, [0x48, 0x89, 0xfb], 3, 0, 7, Img.Fn.f_4011a0.b0, 15,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4011b1 0x48 0xfb (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4011b1 0x48 0xfb (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011b1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011b1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011b4 :=
  step_of_row row4011b1 (next := 0x4011b4) (fun _ => rfl) m active atPC step

noncomputable def row4011b4 : GateEffectSite :=
  effect_4011a0 0x4011b4, [0x8d, 0x42, 0xff], 3, 0, 8, Img.Fn.f_4011a0.b0, 17,
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011b4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011b4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011b7 :=
  step_of_row row4011b4 (next := 0x4011b7) (fun _ => rfl) m active atPC step

noncomputable def row4011b7 : GateEffectSite :=
  effect_4011a0 0x4011b7, [0x83, 0xf8, 0x05], 3, 0, 9, Img.Fn.f_4011a0.b0, 20,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 0x5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 0x5 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011b7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011b7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011ba :=
  step_of_row row4011b7 (next := 0x4011ba) (fun _ => rfl) m active atPC step

noncomputable def row4011c7 : GateEffectSite :=
  effect_4011a0 0x4011c7, [0x83, 0xfa, 0x06], 3, 2, 12, Img.Fn.f_4011a0.b2, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011c7 0xfa 0x6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011c7 0xfa 0x6 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011c7 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011c7) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011ca :=
  step_of_row row4011c7 (next := 0x4011ca) (fun _ => rfl) m active atPC step

noncomputable def row4011ca : GateEffectSite :=
  effect_4011a0 0x4011ca, [0x48, 0xc7, 0xc6, 0xe0, 0x70, 0x40, 0x00], 7, 2, 13, Img.Fn.f_4011a0.b2, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4011ca 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4070e0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4011ca 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4070e0) tsc pf))

theorem step4011ca {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011ca) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011d1 :=
  step_of_row row4011ca (next := 0x4011d1) (fun _ => rfl) m active atPC step

noncomputable def row4011d1 : GateEffectSite :=
  effect_4011a0 0x4011d1, [0x48, 0xc7, 0xc0, 0xc6, 0x72, 0x40, 0x00], 7, 2, 14, Img.Fn.f_4011a0.b2, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4011d1 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4072c6) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4011d1 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4072c6) tsc pf))

theorem step4011d1 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011d1) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011d8 :=
  step_of_row row4011d1 (next := 0x4011d8) (fun _ => rfl) m active atPC step

noncomputable def row4011d8 : GateEffectSite :=
  effect_4011a0 0x4011d8, [0x48, 0x0f, 0x44, 0xc6], 4, 2, 15, Img.Fn.f_4011a0.b2, 7,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x4011d8 4 0x48 (by decide +kernel) 0xc6 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x4011d8 4 0x48 (by decide +kernel) 0xc6 (by decide +kernel) c)) tsc pf))

theorem step4011d8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011d8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011dc :=
  step_of_row row4011d8 (next := 0x4011dc) (fun _ => rfl) m active atPC step

noncomputable def row4011dc : GateEffectSite :=
  effect_4011a0 0x4011dc, [0x48, 0x8b, 0xb3, 0x90, 0x30, 0x10, 0x00], 7, 2, 16, Img.Fn.f_4011a0.b2, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x4011dc 0x48 (by decide +kernel) 6 (.base 3 (.d32 0x103090)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x4011dc 0x48 (by decide +kernel) 6 (.base 3 (.d32 0x103090)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011dc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011dc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011e3 :=
  step_of_row row4011dc (next := 0x4011e3) (fun _ => rfl) m active atPC step

noncomputable def row4011e3 : GateEffectSite :=
  effect_4011a0 0x4011e3, [0x48, 0x0f, 0xce], 3, 2, 17, Img.Fn.f_4011a0.b2, 11,
    (fun tsc pf => (StepEffectAt.of_model (bswap_r64_effect_step 0x4011e3 0x48 (by decide +kernel) 0xce (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (bswap_r64_effect_exact 0x4011e3 0x48 (by decide +kernel) 0xce (by decide +kernel)) tsc pf))

theorem step4011e3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011e3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011e6 :=
  step_of_row row4011e3 (next := 0x4011e6) (fun _ => rfl) m active atPC step

noncomputable def row4011e6 : GateEffectSite :=
  effect_4011a0 0x4011e6, [0x48, 0x39, 0xb3, 0x80, 0x30, 0x00, 0x00], 7, 2, 18, Img.Fn.f_4011a0.b2, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m64_r64_effect_step_data 0x4011e6 0x48 (by decide +kernel) 6 (.base 3 (.d32 0x3080)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m64_r64_effect_exact_data 0x4011e6 0x48 (by decide +kernel) 6 (.base 3 (.d32 0x3080)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011e6 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011e6) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011ed :=
  step_of_row row4011e6 (next := 0x4011ed) (fun _ => rfl) m active atPC step

noncomputable def row4011f3 : GateEffectSite :=
  effect_4011a0 0x4011f3, [0x31, 0xff], 2, 3, 20, Img.Fn.f_4011a0.b3, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x4011f3 0xff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x4011f3 0xff (by decide +kernel)) tsc pf))

theorem step4011f3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011f3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011f5 :=
  step_of_row row4011f3 (next := 0x4011f5) (fun _ => rfl) m active atPC step

noncomputable def row4011f5 : GateEffectSite :=
  effect_4011a0 0x4011f5, [0x83, 0xfa, 0x06], 3, 3, 21, Img.Fn.f_4011a0.b3, 3,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011f5 0xfa 0x6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011f5 0xfa 0x6 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011f5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011f5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011f8 :=
  step_of_row row4011f5 (next := 0x4011f8) (fun _ => rfl) m active atPC step

noncomputable def row4011f8 : GateEffectSite :=
  effect_4011a0 0x4011f8, [0x40, 0x0f, 0x94, 0xc7], 4, 3, 22, Img.Fn.f_4011a0.b3, 5,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_rex_effect_step 0x4011f8 4 0x40 (by decide +kernel) 0xc7 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_rex_effect_exact 0x4011f8 4 0x40 (by decide +kernel) 0xc7 (by decide +kernel) c)) tsc pf))

theorem step4011f8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011f8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011fc :=
  step_of_row row4011f8 (next := 0x4011fc) (fun _ => rfl) m active atPC step

noncomputable def row4011fc : GateEffectSite :=
  effect_4011a0 0x4011fc, [0xc1, 0xe7, 0x18], 3, 3, 23, Img.Fn.f_4011a0.b3, 7,
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_effect_step 0x4011fc 0xe7 0x18 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_effect_exact 0x4011fc 0xe7 0x18 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4011fc {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011fc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011ff :=
  step_of_row row4011fc (next := 0x4011ff) (fun _ => rfl) m active atPC step

noncomputable def row4011ff : GateEffectSite :=
  effect_4011a0 0x4011ff, [0x89, 0xbc, 0x24, 0xe0, 0x01, 0x00, 0x00], 7, 3, 24, Img.Fn.f_4011a0.b3, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data 0x4011ff 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data 0x4011ff 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4011ff {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4011ff) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401206 :=
  step_of_row row4011ff (next := 0x401206) (fun _ => rfl) m active atPC step

noncomputable def row401206 : GateEffectSite :=
  effect_4011a0 0x401206, [0x48, 0x89, 0xb4, 0x24, 0xe4, 0x01, 0x00, 0x00], 8, 3, 25, Img.Fn.f_4011a0.b3, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x401206 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e4)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x401206 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e4)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step401206 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401206) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40120e :=
  step_of_row row401206 (next := 0x40120e) (fun _ => rfl) m active atPC step

noncomputable def row40120e : GateEffectSite :=
  effect_4011a0 0x40120e, [0x4c, 0x8d, 0x79, 0xf8], 4, 3, 26, Img.Fn.f_4011a0.b3, 11,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40120e 0x4c (by decide +kernel) 7 (.base 1 (.d8 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40120e 0x4c (by decide +kernel) 7 (.base 1 (.d8 0xf8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40120e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40120e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401212 :=
  step_of_row row40120e (next := 0x401212) (fun _ => rfl) m active atPC step

noncomputable def row401212 : GateEffectSite :=
  effect_4011a0 0x401212, [0x49, 0x81, 0xff, 0x09, 0x00, 0x10, 0x00], 7, 3, 27, Img.Fn.f_4011a0.b3, 13,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x401212 0x49 0xff 0x100009 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x401212 0x49 0xff 0x100009 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401212 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401212) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401219 :=
  step_of_row row401212 (next := 0x401219) (fun _ => rfl) m active atPC step

noncomputable def row40121f : GateEffectSite :=
  effect_4011a0 0x40121f, [0x49, 0x83, 0xff, 0x10], 4, 4, 29, Img.Fn.f_4011a0.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x40121f 0x49 0xff 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x40121f 0x49 0xff 0x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40121f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40121f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401223 :=
  step_of_row row40121f (next := 0x401223) (fun _ => rfl) m active atPC step

noncomputable def row401229 : GateEffectSite :=
  effect_4011a0 0x401229, [0x49, 0x89, 0xd5], 3, 5, 31, Img.Fn.f_4011a0.b5, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401229 0x49 0xd5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401229 0x49 0xd5 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401229 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401229) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40122c :=
  step_of_row row401229 (next := 0x40122c) (fun _ => rfl) m active atPC step

noncomputable def row40122c : GateEffectSite :=
  effect_4011a0 0x40122c, [0x49, 0x89, 0xcc], 3, 5, 32, Img.Fn.f_4011a0.b5, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40122c 0x49 0xcc (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40122c 0x49 0xcc (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40122c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40122c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40122f :=
  step_of_row row40122c (next := 0x40122f) (fun _ => rfl) m active atPC step

noncomputable def row40122f : GateEffectSite :=
  effect_4011a0 0x40122f, [0x4c, 0x8d, 0xb3, 0x88, 0x30, 0x00, 0x00], 7, 5, 33, Img.Fn.f_4011a0.b5, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40122f 0x4c (by decide +kernel) 6 (.base 3 (.d32 0x3088)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40122f 0x4c (by decide +kernel) 6 (.base 3 (.d32 0x3088)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40122f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40122f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401236 :=
  step_of_row row40122f (next := 0x401236) (fun _ => rfl) m active atPC step

noncomputable def row401236 : GateEffectSite :=
  effect_4011a0 0x401236, [0x48, 0x81, 0xc3, 0x20, 0x30, 0x00, 0x00], 7, 5, 34, Img.Fn.f_4011a0.b5, 7,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm32_effect_step 0x401236 0x48 0xc3 0x3020 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm32_effect_exact 0x401236 0x48 0xc3 0x3020 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401236 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401236) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40123d :=
  step_of_row row401236 (next := 0x40123d) (fun _ => rfl) m active atPC step

noncomputable def row40123d : GateEffectSite :=
  effect_4011a0 0x40123d, [0x48, 0x8d, 0xb4, 0x24, 0xe0, 0x01, 0x00, 0x00], 8, 5, 35, Img.Fn.f_4011a0.b5, 9,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40123d 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40123d 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40123d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40123d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401245 :=
  step_of_row row40123d (next := 0x401245) (fun _ => rfl) m active atPC step

noncomputable def row401245 : GateEffectSite :=
  effect_4011a0 0x401245, [0xb9, 0x0f, 0x00, 0x00, 0x00], 5, 5, 36, Img.Fn.f_4011a0.b5, 11,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401245 0xb9 (by decide +kernel) 0xf) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401245 0xb9 (by decide +kernel) 0xf) tsc pf))

theorem step401245 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401245) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40124a :=
  step_of_row row401245 (next := 0x40124a) (fun _ => rfl) m active atPC step

noncomputable def row40124a : GateEffectSite :=
  effect_4011a0 0x40124a, [0x48, 0x89, 0xdf], 3, 5, 37, Img.Fn.f_4011a0.b5, 13,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40124a 0x48 0xdf (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40124a 0x48 0xdf (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40124a {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40124a) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40124d :=
  step_of_row row40124a (next := 0x40124d) (fun _ => rfl) m active atPC step

noncomputable def row40124d : GateEffectSite :=
  effect_4011a0 0x40124d, [0x48, 0x89, 0xc2], 3, 5, 38, Img.Fn.f_4011a0.b5, 15,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40124d 0x48 0xc2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40124d 0x48 0xc2 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40124d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40124d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401250 :=
  step_of_row row40124d (next := 0x401250) (fun _ => rfl) m active atPC step

noncomputable def row401250 : GateEffectSite :=
  effect_4011a0 0x401250, [0x4d, 0x89, 0xf0], 3, 5, 39, Img.Fn.f_4011a0.b5, 17,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401250 0x4d 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401250 0x4d 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401250 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401250) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401253 :=
  step_of_row row401250 (next := 0x401253) (fun _ => rfl) m active atPC step

noncomputable def row401253 : GateEffectSite :=
  effect_4011a0 0x401253, [0x4d, 0x89, 0xf9], 3, 5, 40, Img.Fn.f_4011a0.b5, 19,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401253 0x4d 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401253 0x4d 0xf9 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401253 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401253) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401256 :=
  step_of_row row401253 (next := 0x401256) (fun _ => rfl) m active atPC step

noncomputable def row40125b : GateEffectSite :=
  effect_4011a0 0x40125b, [0x85, 0xc0], 2, 6, 42, Img.Fn.f_4011a0.b6, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r32_r32_effect_step 0x40125b 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r32_r32_effect_exact 0x40125b 0xc0 (by decide +kernel)) tsc pf))

theorem step40125b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40125b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40125d :=
  step_of_row row40125b (next := 0x40125d) (fun _ => rfl) m active atPC step

noncomputable def row401263 : GateEffectSite :=
  effect_4011a0 0x401263, [0x4c, 0x89, 0xf0], 3, 7, 44, Img.Fn.f_4011a0.b7, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x401263 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x401263 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401263 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401263) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401266 :=
  step_of_row row401263 (next := 0x401266) (fun _ => rfl) m active atPC step

noncomputable def row401266 : GateEffectSite :=
  effect_4011a0 0x401266, [0x49, 0x83, 0xe4, 0x07], 4, 7, 45, Img.Fn.f_4011a0.b7, 4,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x401266 0x49 0xe4 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x401266 0x49 0xe4 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401266 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401266) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40126a :=
  step_of_row row401266 (next := 0x40126a) (fun _ => rfl) m active atPC step

noncomputable def row40126c : GateEffectSite :=
  effect_4011a0 0x40126c, [0x4c, 0x89, 0xf0], 3, 8, 47, Img.Fn.f_4011a0.b8, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40126c 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40126c 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40126c {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40126c) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40126f :=
  step_of_row row40126c (next := 0x40126f) (fun _ => rfl) m active atPC step

noncomputable def row40126f : GateEffectSite :=
  effect_4011a0 0x40126f, [0x90], 1, 8, 48, Img.Fn.f_4011a0.b8, 2,
    (fun tsc pf => (StepEffectAt.of_model (nop_effect_step 0x40126f) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_effect_exact 0x40126f) tsc pf))

theorem step40126f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40126f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401270 :=
  step_of_row row40126f (next := 0x401270) (fun _ => rfl) m active atPC step

noncomputable def row401270 : GateEffectSite :=
  effect_4011a0 0x401270, [0xc6, 0x00, 0x00], 3, 9, 49, Img.Fn.f_4011a0.b9, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401270 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401270 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401270 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401270) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401273 :=
  step_of_row row401270 (next := 0x401273) (fun _ => rfl) m active atPC step

noncomputable def row401273 : GateEffectSite :=
  effect_4011a0 0x401273, [0x48, 0xff, 0xc0], 3, 9, 50, Img.Fn.f_4011a0.b9, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x401273 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x401273 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401273 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401273) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401276 :=
  step_of_row row401273 (next := 0x401276) (fun _ => rfl) m active atPC step

noncomputable def row401276 : GateEffectSite :=
  effect_4011a0 0x401276, [0x49, 0xff, 0xcc], 3, 9, 51, Img.Fn.f_4011a0.b9, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x401276 0x49 0xcc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x401276 0x49 0xcc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step401276 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401276) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401279 :=
  step_of_row row401276 (next := 0x401279) (fun _ => rfl) m active atPC step

noncomputable def row40127b : GateEffectSite :=
  effect_4011a0 0x40127b, [0x4d, 0x01, 0xfe], 3, 10, 53, Img.Fn.f_4011a0.b10, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x40127b 0x4d 0xfe (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x40127b 0x4d 0xfe (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40127b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40127b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40127e :=
  step_of_row row40127b (next := 0x40127e) (fun _ => rfl) m active atPC step

noncomputable def row40127e : GateEffectSite :=
  effect_4011a0 0x40127e, [0x66, 0x90], 2, 10, 54, Img.Fn.f_4011a0.b10, 2,
    (fun tsc pf => (StepEffectAt.of_model (nop_66_effect_step 0x40127e) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_66_effect_exact 0x40127e) tsc pf))

theorem step40127e {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40127e) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401280 :=
  step_of_row row40127e (next := 0x401280) (fun _ => rfl) m active atPC step

noncomputable def row401280 : GateEffectSite :=
  effect_4011a0 0x401280, [0xc6, 0x00, 0x00], 3, 11, 55, Img.Fn.f_4011a0.b11, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401280 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401280 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401280 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401280) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401283 :=
  step_of_row row401280 (next := 0x401283) (fun _ => rfl) m active atPC step

noncomputable def row401283 : GateEffectSite :=
  effect_4011a0 0x401283, [0xc6, 0x40, 0x01, 0x00], 4, 11, 56, Img.Fn.f_4011a0.b11, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401283 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401283 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401283 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401283) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401287 :=
  step_of_row row401283 (next := 0x401287) (fun _ => rfl) m active atPC step

noncomputable def row401287 : GateEffectSite :=
  effect_4011a0 0x401287, [0xc6, 0x40, 0x02, 0x00], 4, 11, 57, Img.Fn.f_4011a0.b11, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401287 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401287 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401287 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401287) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40128b :=
  step_of_row row401287 (next := 0x40128b) (fun _ => rfl) m active atPC step

noncomputable def row40128b : GateEffectSite :=
  effect_4011a0 0x40128b, [0xc6, 0x40, 0x03, 0x00], 4, 11, 58, Img.Fn.f_4011a0.b11, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40128b (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40128b (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40128b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40128b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40128f :=
  step_of_row row40128b (next := 0x40128f) (fun _ => rfl) m active atPC step

noncomputable def row40128f : GateEffectSite :=
  effect_4011a0 0x40128f, [0xc6, 0x40, 0x04, 0x00], 4, 11, 59, Img.Fn.f_4011a0.b11, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40128f (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40128f (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40128f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40128f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401293 :=
  step_of_row row40128f (next := 0x401293) (fun _ => rfl) m active atPC step

noncomputable def row401293 : GateEffectSite :=
  effect_4011a0 0x401293, [0xc6, 0x40, 0x05, 0x00], 4, 11, 60, Img.Fn.f_4011a0.b11, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401293 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401293 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401293 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401293) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x401297 :=
  step_of_row row401293 (next := 0x401297) (fun _ => rfl) m active atPC step

noncomputable def row401297 : GateEffectSite :=
  effect_4011a0 0x401297, [0xc6, 0x40, 0x06, 0x00], 4, 11, 61, Img.Fn.f_4011a0.b11, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401297 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401297 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step401297 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x401297) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40129b :=
  step_of_row row401297 (next := 0x40129b) (fun _ => rfl) m active atPC step

noncomputable def row40129b : GateEffectSite :=
  effect_4011a0 0x40129b, [0xc6, 0x40, 0x07, 0x00], 4, 11, 62, Img.Fn.f_4011a0.b11, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40129b (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40129b (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

theorem step40129b {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40129b) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40129f :=
  step_of_row row40129b (next := 0x40129f) (fun _ => rfl) m active atPC step

noncomputable def row40129f : GateEffectSite :=
  effect_4011a0 0x40129f, [0x48, 0x83, 0xc0, 0x08], 4, 11, 63, Img.Fn.f_4011a0.b11, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x40129f 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x40129f 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40129f {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40129f) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4012a3 :=
  step_of_row row40129f (next := 0x4012a3) (fun _ => rfl) m active atPC step

noncomputable def row4012a3 : GateEffectSite :=
  effect_4011a0 0x4012a3, [0x4c, 0x39, 0xf0], 3, 11, 64, Img.Fn.f_4011a0.b11, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4012a3 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4012a3 0x4c 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4012a3 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4012a3) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4012a6 :=
  step_of_row row4012a3 (next := 0x4012a6) (fun _ => rfl) m active atPC step

noncomputable def row4030e0 : GateEffectSite :=
  effect_4011a0 0x4030e0, [0x31, 0xc0], 2, 115, 1161, Img.Fn.f_4011a0.b115, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x4030e0 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x4030e0 0xc0 (by decide +kernel)) tsc pf))

theorem step4030e0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030e0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4030e2 :=
  step_of_row row4030e0 (next := 0x4030e2) (fun _ => rfl) m active atPC step

noncomputable def row4030e2 : GateEffectSite :=
  effect_4011a0 0x4030e2, [0x41, 0x83, 0xfd, 0x06], 4, 115, 1162, Img.Fn.f_4011a0.b115, 3,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x4030e2 0x41 0xfd 0x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x4030e2 0x41 0xfd 0x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4030e2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030e2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4030e6 :=
  step_of_row row4030e2 (next := 0x4030e6) (fun _ => rfl) m active atPC step

noncomputable def row4030ec : GateEffectSite :=
  effect_4011a0 0x4030ec, [0x41, 0x0f, 0xb7, 0x0e], 4, 116, 1164, Img.Fn.f_4011a0.b116, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m16_rex_effect_step_data 0x4030ec 0x41 (by decide +kernel) 1 (.base 14 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m16_rex_effect_exact_data 0x4030ec 0x41 (by decide +kernel) 1 (.base 14 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4030ec {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030ec) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4030f0 :=
  step_of_row row4030ec (next := 0x4030f0) (fun _ => rfl) m active atPC step

noncomputable def row4030f0 : GateEffectSite :=
  effect_4011a0 0x4030f0, [0x41, 0x0f, 0xb6, 0x56, 0x02], 5, 116, 1165, Img.Fn.f_4011a0.b116, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_rex_effect_step_data 0x4030f0 0x41 (by decide +kernel) 2 (.base 14 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_rex_effect_exact_data 0x4030f0 0x41 (by decide +kernel) 2 (.base 14 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4030f0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030f0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4030f5 :=
  step_of_row row4030f0 (next := 0x4030f5) (fun _ => rfl) m active atPC step

noncomputable def row4030f5 : GateEffectSite :=
  effect_4011a0 0x4030f5, [0xc1, 0xe2, 0x10], 3, 116, 1166, Img.Fn.f_4011a0.b116, 5,
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_effect_step 0x4030f5 0xe2 0x10 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_effect_exact 0x4030f5 0xe2 0x10 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4030f5 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030f5) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4030f8 :=
  step_of_row row4030f5 (next := 0x4030f8) (fun _ => rfl) m active atPC step

noncomputable def row4030f8 : GateEffectSite :=
  effect_4011a0 0x4030f8, [0x09, 0xca], 2, 116, 1167, Img.Fn.f_4011a0.b116, 7,
    (fun tsc pf => (StepEffectAt.of_model (or_r32_r32_effect_step 0x4030f8 0xca (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (or_r32_r32_effect_exact 0x4030f8 0xca (by decide +kernel)) tsc pf))

theorem step4030f8 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030f8) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4030fa :=
  step_of_row row4030f8 (next := 0x4030fa) (fun _ => rfl) m active atPC step

noncomputable def row4030fa : GateEffectSite :=
  effect_4011a0 0x4030fa, [0x81, 0xe2, 0xff, 0xff, 0xff, 0x00], 6, 116, 1168, Img.Fn.f_4011a0.b116, 9,
    (fun tsc pf => (StepEffectAt.of_model (and_r32_imm32_effect_step 0x4030fa 0xe2 0xffffff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r32_imm32_effect_exact 0x4030fa 0xe2 0xffffff (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4030fa {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4030fa) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403100 :=
  step_of_row row4030fa (next := 0x403100) (fun _ => rfl) m active atPC step

noncomputable def row403100 : GateEffectSite :=
  effect_4011a0 0x403100, [0x81, 0xfa, 0x45, 0x4e, 0x44, 0x00], 6, 116, 1169, Img.Fn.f_4011a0.b116, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step 0x403100 0xfa 0x444e45 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact 0x403100 0xfa 0x444e45 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step403100 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x403100) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x403106 :=
  step_of_row row403100 (next := 0x403106) (fun _ => rfl) m active atPC step

noncomputable def row405713 : GateEffectSite :=
  effect_4011a0 0x405713, [0xbf, 0x08, 0x00, 0x00, 0x00], 5, 281, 2692, Img.Fn.f_4011a0.b281, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x405713 0xbf (by decide +kernel) 0x8) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x405713 0xbf (by decide +kernel) 0x8) tsc pf))

theorem step405713 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405713) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405718 :=
  step_of_row row405713 (next := 0x405718) (fun _ => rfl) m active atPC step

noncomputable def row405718 : GateEffectSite :=
  effect_4011a0 0x405718, [0xba, 0x10, 0x00, 0x10, 0x00], 5, 281, 2693, Img.Fn.f_4011a0.b281, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x405718 0xba (by decide +kernel) 0x100010) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x405718 0xba (by decide +kernel) 0x100010) tsc pf))

theorem step405718 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405718) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40571d :=
  step_of_row row405718 (next := 0x40571d) (fun _ => rfl) m active atPC step

noncomputable def row40571d : GateEffectSite :=
  effect_4011a0 0x40571d, [0x48, 0x89, 0xce], 3, 281, 2694, Img.Fn.f_4011a0.b281, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40571d 0x48 0xce (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40571d 0x48 0xce (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step40571d {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x40571d) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405720 :=
  step_of_row row40571d (next := 0x405720) (fun _ => rfl) m active atPC step

noncomputable def row4057dd : GateEffectSite :=
  effect_4011a0 0x4057dd, [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff], 7, 295, 2738, Img.Fn.f_4011a0.b295, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4057dd 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4057dd 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff) tsc pf))

theorem step4057dd {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057dd) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057e4 :=
  step_of_row row4057dd (next := 0x4057e4) (fun _ => rfl) m active atPC step

noncomputable def row4057e4 : GateEffectSite :=
  effect_4011a0 0x4057e4, [0x48, 0x81, 0xc4, 0xf8, 0x05, 0x00, 0x00], 7, 296, 2739, Img.Fn.f_4011a0.b296, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm32_effect_step 0x4057e4 0x48 0xc4 0x5f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm32_effect_exact 0x4057e4 0x48 0xc4 0x5f8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step4057e4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057e4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057eb :=
  step_of_row row4057e4 (next := 0x4057eb) (fun _ => rfl) m active atPC step

noncomputable def row4057eb : GateEffectSite :=
  effect_4011a0 0x4057eb, [0x5b], 1, 296, 2740, Img.Fn.f_4011a0.b296, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4057eb 0x5b (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4057eb 0x5b (by decide +kernel))) tsc pf))

theorem step4057eb {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057eb) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057ec :=
  step_of_row row4057eb (next := 0x4057ec) (fun _ => rfl) m active atPC step

noncomputable def row4057ec : GateEffectSite :=
  effect_4011a0 0x4057ec, [0x41, 0x5c], 2, 296, 2741, Img.Fn.f_4011a0.b296, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4057ec 0x41 0x5c (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4057ec 0x41 0x5c (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4057ec {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057ec) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057ee :=
  step_of_row row4057ec (next := 0x4057ee) (fun _ => rfl) m active atPC step

noncomputable def row4057ee : GateEffectSite :=
  effect_4011a0 0x4057ee, [0x41, 0x5d], 2, 296, 2742, Img.Fn.f_4011a0.b296, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4057ee 0x41 0x5d (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4057ee 0x41 0x5d (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4057ee {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057ee) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057f0 :=
  step_of_row row4057ee (next := 0x4057f0) (fun _ => rfl) m active atPC step

noncomputable def row4057f0 : GateEffectSite :=
  effect_4011a0 0x4057f0, [0x41, 0x5e], 2, 296, 2743, Img.Fn.f_4011a0.b296, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4057f0 0x41 0x5e (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4057f0 0x41 0x5e (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4057f0 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057f0) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057f2 :=
  step_of_row row4057f0 (next := 0x4057f2) (fun _ => rfl) m active atPC step

noncomputable def row4057f2 : GateEffectSite :=
  effect_4011a0 0x4057f2, [0x41, 0x5f], 2, 296, 2744, Img.Fn.f_4011a0.b296, 16,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4057f2 0x41 0x5f (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4057f2 0x41 0x5f (by decide +kernel) (by decide +kernel))) tsc pf))

theorem step4057f2 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057f2) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057f4 :=
  step_of_row row4057f2 (next := 0x4057f4) (fun _ => rfl) m active atPC step

noncomputable def row4057f4 : GateEffectSite :=
  effect_4011a0 0x4057f4, [0x5d], 1, 296, 2745, Img.Fn.f_4011a0.b296, 19,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4057f4 0x5d (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4057f4 0x5d (by decide +kernel))) tsc pf))

theorem step4057f4 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4057f4) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4057f5 :=
  step_of_row row4057f4 (next := 0x4057f5) (fun _ => rfl) m active atPC step

noncomputable def row405e30 : GateEffectSite :=
  effect_405e30 0x405e30, [0x55], 1, 0, 0, Img.Fn.f_405e30.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x405e30 0x55 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x405e30 0x55 (by decide +kernel))) tsc pf))

theorem step405e30 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405e30) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405e31 :=
  step_of_row row405e30 (next := 0x405e31) (fun _ => rfl) m active atPC step

noncomputable def row405e31 : GateEffectSite :=
  effect_405e30 0x405e31, [0x48, 0x89, 0xe5], 3, 0, 1, Img.Fn.f_405e30.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x405e31 0x48 0xe5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x405e31 0x48 0xe5 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step405e31 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405e31) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405e34 :=
  step_of_row row405e31 (next := 0x405e34) (fun _ => rfl) m active atPC step

noncomputable def row405e40 : GateEffectSite :=
  effect_405e40 0x405e40, [0x55], 1, 0, 0, Img.Fn.f_405e40.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x405e40 0x55 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x405e40 0x55 (by decide +kernel))) tsc pf))

theorem step405e40 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405e40) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405e41 :=
  step_of_row row405e40 (next := 0x405e41) (fun _ => rfl) m active atPC step

noncomputable def row405e41 : GateEffectSite :=
  effect_405e40 0x405e41, [0x48, 0x89, 0xe5], 3, 0, 1, Img.Fn.f_405e40.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x405e41 0x48 0xe5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x405e41 0x48 0xe5 (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step405e41 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x405e41) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x405e44 :=
  step_of_row row405e41 (next := 0x405e44) (fun _ => rfl) m active atPC step

def reqEndStraight : List (BitVec 64 × BitVec 64) := [
  (0x400014, 0x400016),
  (0x400016, 0x400019),
  (0x400019, 0x400020),
  (0x400025, 0x400028),
  (0x400028, 0x40002a),
  (0x40002a, 0x40002d),
  (0x40002d, 0x400034),
  (0x400034, 0x400039),
  (0x400039, 0x40003b),
  (0x400043, 0x400046),
  (0x400047, 0x400049),
  (0x400049, 0x400050),
  (0x400050, 0x400057),
  (0x400057, 0x40005a),
  (0x40005c, 0x400063),
  (0x400063, 0x40006a),
  (0x40006a, 0x40006d),
  (0x40006f, 0x400076),
  (0x400076, 0x40007d),
  (0x40007d, 0x400080),
  (0x4003f0, 0x4003f1),
  (0x4009a6, 0x4009aa),
  (0x4009aa, 0x4009ab),
  (0x4009ab, 0x4009ad),
  (0x4009ad, 0x4009af),
  (0x4009af, 0x4009b1),
  (0x4009b1, 0x4009b3),
  (0x4009b3, 0x4009b4),
  (0x400e89, 0x400e90),
  (0x400e90, 0x400e97),
  (0x400e97, 0x400e9a),
  (0x400e9a, 0x400e9d),
  (0x400ea2, 0x400ea5),
  (0x400eab, 0x400eaf),
  (0x401005, 0x40100a),
  (0x40100c, 0x40100f),
  (0x40100f, 0x401016),
  (0x401016, 0x40101a),
  (0x40101c, 0x40101f),
  (0x40101f, 0x401022),
  (0x401022, 0x401025),
  (0x401027, 0x40102b),
  (0x40102d, 0x401034),
  (0x401034, 0x401037),
  (0x401037, 0x40103b),
  (0x40103b, 0x40103f),
  (0x40103f, 0x401043),
  (0x401043, 0x401047),
  (0x401047, 0x40104b),
  (0x40104b, 0x40104f),
  (0x40104f, 0x401053),
  (0x401053, 0x401057),
  (0x401057, 0x40105a),
  (0x4011a0, 0x4011a1),
  (0x4011a1, 0x4011a3),
  (0x4011a3, 0x4011a5),
  (0x4011a5, 0x4011a7),
  (0x4011a7, 0x4011a9),
  (0x4011a9, 0x4011aa),
  (0x4011aa, 0x4011b1),
  (0x4011b1, 0x4011b4),
  (0x4011b4, 0x4011b7),
  (0x4011b7, 0x4011ba),
  (0x4011c7, 0x4011ca),
  (0x4011ca, 0x4011d1),
  (0x4011d1, 0x4011d8),
  (0x4011d8, 0x4011dc),
  (0x4011dc, 0x4011e3),
  (0x4011e3, 0x4011e6),
  (0x4011e6, 0x4011ed),
  (0x4011f3, 0x4011f5),
  (0x4011f5, 0x4011f8),
  (0x4011f8, 0x4011fc),
  (0x4011fc, 0x4011ff),
  (0x4011ff, 0x401206),
  (0x401206, 0x40120e),
  (0x40120e, 0x401212),
  (0x401212, 0x401219),
  (0x40121f, 0x401223),
  (0x401229, 0x40122c),
  (0x40122c, 0x40122f),
  (0x40122f, 0x401236),
  (0x401236, 0x40123d),
  (0x40123d, 0x401245),
  (0x401245, 0x40124a),
  (0x40124a, 0x40124d),
  (0x40124d, 0x401250),
  (0x401250, 0x401253),
  (0x401253, 0x401256),
  (0x40125b, 0x40125d),
  (0x401263, 0x401266),
  (0x401266, 0x40126a),
  (0x40126c, 0x40126f),
  (0x40126f, 0x401270),
  (0x401270, 0x401273),
  (0x401273, 0x401276),
  (0x401276, 0x401279),
  (0x40127b, 0x40127e),
  (0x40127e, 0x401280),
  (0x401280, 0x401283),
  (0x401283, 0x401287),
  (0x401287, 0x40128b),
  (0x40128b, 0x40128f),
  (0x40128f, 0x401293),
  (0x401293, 0x401297),
  (0x401297, 0x40129b),
  (0x40129b, 0x40129f),
  (0x40129f, 0x4012a3),
  (0x4012a3, 0x4012a6),
  (0x4030e0, 0x4030e2),
  (0x4030e2, 0x4030e6),
  (0x4030ec, 0x4030f0),
  (0x4030f0, 0x4030f5),
  (0x4030f5, 0x4030f8),
  (0x4030f8, 0x4030fa),
  (0x4030fa, 0x403100),
  (0x403100, 0x403106),
  (0x405713, 0x405718),
  (0x405718, 0x40571d),
  (0x40571d, 0x405720),
  (0x4057dd, 0x4057e4),
  (0x4057e4, 0x4057eb),
  (0x4057eb, 0x4057ec),
  (0x4057ec, 0x4057ee),
  (0x4057ee, 0x4057f0),
  (0x4057f0, 0x4057f2),
  (0x4057f2, 0x4057f4),
  (0x4057f4, 0x4057f5),
  (0x405e30, 0x405e31),
  (0x405e31, 0x405e34),
  (0x405e40, 0x405e41),
  (0x405e41, 0x405e44)
]

theorem reqEnd_straight_step {pc next : BitVec 64}
    (mem : (pc, next) ∈ reqEndStraight)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = next := by
  simp only [reqEndStraight, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem

  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact step400014 m active atPC step
  · exact step400016 m active atPC step
  · exact step400019 m active atPC step
  · exact step400025 m active atPC step
  · exact step400028 m active atPC step
  · exact step40002a m active atPC step
  · exact step40002d m active atPC step
  · exact step400034 m active atPC step
  · exact step400039 m active atPC step
  · exact step400043 m active atPC step
  · exact step400047 m active atPC step
  · exact step400049 m active atPC step
  · exact step400050 m active atPC step
  · exact step400057 m active atPC step
  · exact step40005c m active atPC step
  · exact step400063 m active atPC step
  · exact step40006a m active atPC step
  · exact step40006f m active atPC step
  · exact step400076 m active atPC step
  · exact step40007d m active atPC step
  · exact step4003f0 m active atPC step
  · exact step4009a6 m active atPC step
  · exact step4009aa m active atPC step
  · exact step4009ab m active atPC step
  · exact step4009ad m active atPC step
  · exact step4009af m active atPC step
  · exact step4009b1 m active atPC step
  · exact step4009b3 m active atPC step
  · exact step400e89 m active atPC step
  · exact step400e90 m active atPC step
  · exact step400e97 m active atPC step
  · exact step400e9a m active atPC step
  · exact step400ea2 m active atPC step
  · exact step400eab m active atPC step
  · exact step401005 m active atPC step
  · exact step40100c m active atPC step
  · exact step40100f m active atPC step
  · exact step401016 m active atPC step
  · exact step40101c m active atPC step
  · exact step40101f m active atPC step
  · exact step401022 m active atPC step
  · exact step401027 m active atPC step
  · exact step40102d m active atPC step
  · exact step401034 m active atPC step
  · exact step401037 m active atPC step
  · exact step40103b m active atPC step
  · exact step40103f m active atPC step
  · exact step401043 m active atPC step
  · exact step401047 m active atPC step
  · exact step40104b m active atPC step
  · exact step40104f m active atPC step
  · exact step401053 m active atPC step
  · exact step401057 m active atPC step
  · exact step4011a0 m active atPC step
  · exact step4011a1 m active atPC step
  · exact step4011a3 m active atPC step
  · exact step4011a5 m active atPC step
  · exact step4011a7 m active atPC step
  · exact step4011a9 m active atPC step
  · exact step4011aa m active atPC step
  · exact step4011b1 m active atPC step
  · exact step4011b4 m active atPC step
  · exact step4011b7 m active atPC step
  · exact step4011c7 m active atPC step
  · exact step4011ca m active atPC step
  · exact step4011d1 m active atPC step
  · exact step4011d8 m active atPC step
  · exact step4011dc m active atPC step
  · exact step4011e3 m active atPC step
  · exact step4011e6 m active atPC step
  · exact step4011f3 m active atPC step
  · exact step4011f5 m active atPC step
  · exact step4011f8 m active atPC step
  · exact step4011fc m active atPC step
  · exact step4011ff m active atPC step
  · exact step401206 m active atPC step
  · exact step40120e m active atPC step
  · exact step401212 m active atPC step
  · exact step40121f m active atPC step
  · exact step401229 m active atPC step
  · exact step40122c m active atPC step
  · exact step40122f m active atPC step
  · exact step401236 m active atPC step
  · exact step40123d m active atPC step
  · exact step401245 m active atPC step
  · exact step40124a m active atPC step
  · exact step40124d m active atPC step
  · exact step401250 m active atPC step
  · exact step401253 m active atPC step
  · exact step40125b m active atPC step
  · exact step401263 m active atPC step
  · exact step401266 m active atPC step
  · exact step40126c m active atPC step
  · exact step40126f m active atPC step
  · exact step401270 m active atPC step
  · exact step401273 m active atPC step
  · exact step401276 m active atPC step
  · exact step40127b m active atPC step
  · exact step40127e m active atPC step
  · exact step401280 m active atPC step
  · exact step401283 m active atPC step
  · exact step401287 m active atPC step
  · exact step40128b m active atPC step
  · exact step40128f m active atPC step
  · exact step401293 m active atPC step
  · exact step401297 m active atPC step
  · exact step40129b m active atPC step
  · exact step40129f m active atPC step
  · exact step4012a3 m active atPC step
  · exact step4030e0 m active atPC step
  · exact step4030e2 m active atPC step
  · exact step4030ec m active atPC step
  · exact step4030f0 m active atPC step
  · exact step4030f5 m active atPC step
  · exact step4030f8 m active atPC step
  · exact step4030fa m active atPC step
  · exact step403100 m active atPC step
  · exact step405713 m active atPC step
  · exact step405718 m active atPC step
  · exact step40571d m active atPC step
  · exact step4057dd m active atPC step
  · exact step4057e4 m active atPC step
  · exact step4057eb m active atPC step
  · exact step4057ec m active atPC step
  · exact step4057ee m active atPC step
  · exact step4057f0 m active atPC step
  · exact step4057f2 m active atPC step
  · exact step4057f4 m active atPC step
  · exact step405e30 m active atPC step
  · exact step405e31 m active atPC step
  · exact step405e40 m active atPC step
  · exact step405e41 m active atPC step

end ProvableZdr.Gate.Proof.Receive.ReqEndRows
