import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Img.Fn.f_400000
import ProvableZdr.Gate.Img.Fn.f_400980
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

/-! # Certified straight-line rows for `_start` (`0x400003`) and `gate_main` (part A: `0x400980..0x400f00`) -/

namespace ProvableZdr.Gate.Proof.Receive.MainRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup CryptoBridge

def InMainBody (pc : Nat) : Prop :=
  0x40098e ≤ pc ∧ pc < 0x4011a0 ∧ ¬ (0x4009a6 ≤ pc ∧ pc ≤ 0x4009b4)

def MainBodyStepOut (s u : KernelState) (i : StepInputs) (es : List Event) : Prop :=
  Control.selected u ∧ u.regValue .rsp = s.regValue .rsp ∧
    stackChange ⟨s, .run i, u, es⟩ = .keep ∧
    u.RIP ≠ 0x40000a ∧ ¬ (0x400980 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x40098a)

local macro "effect_400000 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400000.fn,Img.place_f_400000⟩,$blk,$idx,($body Img.place_f_400000)⟩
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

theorem no_rsp_of_writes {e : X86Proofs.Effect}
    (h : e.writes.all (fun w => match w.component with | .reg r => decide (r ≠ 4) | _ => true) = true) :
    Component.reg 4 ∉ e.components := by
  intro hm
  simp only [Effect.components, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (⟨w, hw, heq⟩ | hm) | hm
  · have h1 := List.all_eq_true.mp h w hw
    rw [heq] at h1
    simp at h1
  · cases hfl : e.flags <;> simp [hfl] at hm
  · cases hm

theorem body_row_step {h s i u es} (row : GateEffectSite) (next : BitVec 64)
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (hRip : ∀ st, (row.effect st).rip = next)
    (hNoRsp : ∀ st, (row.effect st).writes.all
      (fun w => match w.component with | .reg r => decide (r ≠ 4) | _ => true) = true)
    (hKeep : gateKeepsFrames row.pc.toNat = true)
    (hNotStart : next ≠ 0x40000a)
    (hNotProl : ¬ (0x400980 ≤ next.toNat ∧ next.toNat ≤ 0x40098a)) :
    MainBodyStepOut s u i es := by
  obtain ⟨holds, ext⟩ := row.step m active atPC step
  have selU : Control.selected u := selected_of_tables active (by unfold KernelTables; rw [ext])
  have hsp : u.regValue .rsp = s.regValue .rsp :=
    holds.agrees.agree (.reg 4) (no_rsp_of_writes (hNoRsp _)) rfl
  have hrip : u.RIP = next := holds.rip.trans (hRip _)
  exact ⟨selU, hsp, stackChange_of_keepPC (atPC ▸ hKeep), hrip ▸ hNotStart, hrip ▸ hNotProl⟩

noncomputable def row400003 : GateEffectSite :=
  effect_400000 0x400003, [0x48, 0x8d, 0x25, 0xf6, 0xbf, 0x04, 0x00], 7, 0, 1, Img.Fn.f_400000.b0, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400003 0x48 (by decide +kernel) 4 (.rip (Img.place_f_400000.rel32 Img.Fn.f_400000.code 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400003 0x48 (by decide +kernel) 4 (.rip (Img.place_f_400000.rel32 Img.Fn.f_400000.code 0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step_400003 {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400003) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x40000a ∧ u.regValue .rsp = 0x44c000 ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep := by
  obtain ⟨holds, ext⟩ := row400003.step m active atPC step
  have selU : Control.selected u := selected_of_tables active (by unfold KernelTables; rw [ext])
  have hrip : u.RIP = 0x40000a := holds.rip
  have hsp : u.regValue .rsp = 0x44c000 := by
    have hw := holds.writes
    change u.regValue .rsp = (0x400003 : BitVec 64) + BitVec.ofNat 64 (leaLen (.rip (Img.place_f_400000.rel32 Img.Fn.f_400000.code 0))) +
      (Img.place_f_400000.rel32 Img.Fn.f_400000.code 0).signExtend 64 at hw
    exact hw.trans (by decide +kernel)
  exact ⟨selU, hrip, hsp, stackChange_of_keepPC (by rw [atPC]; decide +kernel)⟩

noncomputable def row400980 : GateEffectSite :=
  effect_400980 0x400980, [0x55], 1, 0, 0, Img.Fn.f_400980.b0, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x400980 0x55 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x400980 0x55 (by decide +kernel))) tsc pf))

noncomputable def row400981 : GateEffectSite :=
  effect_400980 0x400981, [0x41, 0x57], 2, 0, 1, Img.Fn.f_400980.b0, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x400981 0x41 0x57 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x400981 0x41 0x57 (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400983 : GateEffectSite :=
  effect_400980 0x400983, [0x41, 0x56], 2, 0, 2, Img.Fn.f_400980.b0, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x400983 0x41 0x56 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x400983 0x41 0x56 (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400985 : GateEffectSite :=
  effect_400980 0x400985, [0x41, 0x55], 2, 0, 3, Img.Fn.f_400980.b0, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x400985 0x41 0x55 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x400985 0x41 0x55 (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400987 : GateEffectSite :=
  effect_400980 0x400987, [0x41, 0x54], 2, 0, 4, Img.Fn.f_400980.b0, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_rex_effect_step_data 0x400987 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_rex_effect_exact_data 0x400987 0x41 0x54 (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400989 : GateEffectSite :=
  effect_400980 0x400989, [0x53], 1, 0, 5, Img.Fn.f_400980.b0, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (push_r64_effect_step_data 0x400989 0x53 (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (push_r64_effect_exact_data 0x400989 0x53 (by decide +kernel))) tsc pf))

noncomputable def row40098a : GateEffectSite :=
  effect_400980 0x40098a, [0x48, 0x83, 0xec, 0x28], 4, 0, 6, Img.Fn.f_400980.b0, 13,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_imm8_effect_step 0x40098a 0x48 0xec 0x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_imm8_effect_exact 0x40098a 0x48 0xec 0x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40098e : GateEffectSite :=
  effect_400980 0x40098e, [0x66, 0x90], 2, 0, 7, Img.Fn.f_400980.b0, 14,
    (fun tsc pf => (StepEffectAt.of_model (nop_66_effect_step 0x40098e) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_66_effect_exact 0x40098e) tsc pf))

noncomputable def row400995 : GateEffectSite :=
  effect_400980 0x400995, [0x48, 0x83, 0xf8, 0xfc], 4, 2, 9, Img.Fn.f_400980.b2, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400995 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400995 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40099b : GateEffectSite :=
  effect_400980 0x40099b, [0x49, 0x89, 0xc6], 3, 3, 11, Img.Fn.f_400980.b3, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40099b 0x49 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40099b 0x49 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40099e : GateEffectSite :=
  effect_400980 0x40099e, [0x48, 0x3d, 0xff, 0xff, 0xff, 0x7f], 6, 3, 12, Img.Fn.f_400980.b3, 4,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x40099e 0x48 0x7fffffff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x40099e 0x48 0x7fffffff (by decide +kernel)) tsc pf))

noncomputable def row4009a6 : GateEffectSite :=
  effect_400980 0x4009a6, [0x48, 0x83, 0xc4, 0x28], 4, 4, 14, Img.Fn.f_400980.b4, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4009a6 0x48 0xc4 0x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4009a6 0x48 0xc4 0x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009aa : GateEffectSite :=
  effect_400980 0x4009aa, [0x5b], 1, 4, 15, Img.Fn.f_400980.b4, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4009aa 0x5b (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4009aa 0x5b (by decide +kernel))) tsc pf))

noncomputable def row4009ab : GateEffectSite :=
  effect_400980 0x4009ab, [0x41, 0x5c], 2, 4, 16, Img.Fn.f_400980.b4, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009ab 0x41 0x5c (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009ab 0x41 0x5c (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row4009ad : GateEffectSite :=
  effect_400980 0x4009ad, [0x41, 0x5d], 2, 4, 17, Img.Fn.f_400980.b4, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009ad 0x41 0x5d (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009ad 0x41 0x5d (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row4009af : GateEffectSite :=
  effect_400980 0x4009af, [0x41, 0x5e], 2, 4, 18, Img.Fn.f_400980.b4, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009af 0x41 0x5e (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009af 0x41 0x5e (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row4009b1 : GateEffectSite :=
  effect_400980 0x4009b1, [0x41, 0x5f], 2, 4, 19, Img.Fn.f_400980.b4, 16,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_rex_effect_step_data 0x4009b1 0x41 0x5f (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_rex_effect_exact_data 0x4009b1 0x41 0x5f (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row4009b3 : GateEffectSite :=
  effect_400980 0x4009b3, [0x5d], 1, 4, 20, Img.Fn.f_400980.b4, 19,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (pop_r64_effect_step_data 0x4009b3 0x5d (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (pop_r64_effect_exact_data 0x4009b3 0x5d (by decide +kernel))) tsc pf))

noncomputable def row4009b5 : GateEffectSite :=
  effect_400980 0x4009b5, [0x48, 0xc7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00], 9, 5, 22, Img.Fn.f_400980.b5, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4009b5 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x18)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4009b5 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x18)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4009be : GateEffectSite :=
  effect_400980 0x4009be, [0x48, 0xc7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00], 9, 5, 23, Img.Fn.f_400980.b5, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4009be 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4009be 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4009c7 : GateEffectSite :=
  effect_400980 0x4009c7, [0xbb, 0x10, 0x00, 0x00, 0x00], 5, 5, 24, Img.Fn.f_400980.b5, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x4009c7 0xbb (by decide +kernel) 0x10) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x4009c7 0xbb (by decide +kernel) 0x10) tsc pf))

noncomputable def row4009cc : GateEffectSite :=
  effect_400980 0x4009cc, [0x4c, 0x8d, 0x7c, 0x24, 0x10], 5, 5, 25, Img.Fn.f_400980.b5, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x4009cc 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x4009cc 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009d1 : GateEffectSite :=
  effect_400980 0x4009d1, [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2e, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00], 15, 5, 26, Img.Fn.f_400980.b5, 6,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x4009d1 [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x4009d1 [0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009e0 : GateEffectSite :=
  effect_400980 0x4009e0, [0x4c, 0x89, 0xf7], 3, 6, 27, Img.Fn.f_400980.b6, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4009e0 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4009e0 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009e3 : GateEffectSite :=
  effect_400980 0x4009e3, [0x4c, 0x89, 0xfe], 3, 6, 28, Img.Fn.f_400980.b6, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4009e3 0x4c 0xfe (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4009e3 0x4c 0xfe (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009e6 : GateEffectSite :=
  effect_400980 0x4009e6, [0x48, 0x89, 0xda], 3, 6, 29, Img.Fn.f_400980.b6, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4009e6 0x48 0xda (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4009e6 0x48 0xda (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009ee : GateEffectSite :=
  effect_400980 0x4009ee, [0x48, 0x83, 0xf8, 0xfc], 4, 7, 31, Img.Fn.f_400980.b7, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x4009ee 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x4009ee 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009f4 : GateEffectSite :=
  effect_400980 0x4009f4, [0x48, 0x85, 0xc0], 3, 8, 33, Img.Fn.f_400980.b8, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x4009f4 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x4009f4 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009f9 : GateEffectSite :=
  effect_400980 0x4009f9, [0x48, 0x39, 0xc3], 3, 9, 35, Img.Fn.f_400980.b9, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4009f9 0x48 0xc3 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4009f9 0x48 0xc3 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4009fe : GateEffectSite :=
  effect_400980 0x4009fe, [0x49, 0x01, 0xc7], 3, 10, 37, Img.Fn.f_400980.b10, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x4009fe 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x4009fe 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a01 : GateEffectSite :=
  effect_400980 0x400a01, [0x48, 0x29, 0xc3], 3, 10, 38, Img.Fn.f_400980.b10, 4,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x400a01 0x48 0xc3 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x400a01 0x48 0xc3 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a06 : GateEffectSite :=
  effect_400980 0x400a06, [0x48, 0xb8, 0x4d, 0x41, 0x52, 0x4b, 0x45, 0x52, 0x0a, 0x00], 10, 11, 40, Img.Fn.f_400980.b11, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x400a06 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0xa52454b52414d) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x400a06 0x48 0xb8 (by decide +kernel) (by decide +kernel) 0xa52454b52414d) tsc pf))

noncomputable def row400a10 : GateEffectSite :=
  effect_400980 0x400a10, [0x48, 0x33, 0x44, 0x24, 0x18], 5, 11, 41, Img.Fn.f_400980.b11, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (xor_r64_m64_effect_step_data 0x400a10 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d8 0x18)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (xor_r64_m64_effect_exact_data 0x400a10 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d8 0x18)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400a15 : GateEffectSite :=
  effect_400980 0x400a15, [0x48, 0xb9, 0x5a, 0x44, 0x52, 0x2d, 0x45, 0x49, 0x46, 0x2d], 10, 11, 42, Img.Fn.f_400980.b11, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm64_effect_step 0x400a15 0x48 0xb9 (by decide +kernel) (by decide +kernel) 0x2d4649452d52445a) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm64_effect_exact 0x400a15 0x48 0xb9 (by decide +kernel) (by decide +kernel) 0x2d4649452d52445a) tsc pf))

noncomputable def row400a1f : GateEffectSite :=
  effect_400980 0x400a1f, [0x48, 0x33, 0x4c, 0x24, 0x10], 5, 11, 43, Img.Fn.f_400980.b11, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (xor_r64_m64_effect_step_data 0x400a1f 0x48 (by decide +kernel) 1 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (xor_r64_m64_effect_exact_data 0x400a1f 0x48 (by decide +kernel) 1 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400a24 : GateEffectSite :=
  effect_400980 0x400a24, [0x48, 0x09, 0xc1], 3, 11, 44, Img.Fn.f_400980.b11, 10,
    (fun tsc pf => (StepEffectAt.of_model (or_r64_r64_effect_step 0x400a24 0x48 0xc1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (or_r64_r64_effect_exact 0x400a24 0x48 0xc1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a2d : GateEffectSite :=
  effect_400980 0x400a2d, [0xc6, 0x44, 0x24, 0x08, 0x00], 5, 12, 46, Img.Fn.f_400980.b12, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400a2d (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400a2d (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400a32 : GateEffectSite :=
  effect_400980 0x400a32, [0x48, 0x8d, 0x5c, 0x24, 0x08], 5, 12, 47, Img.Fn.f_400980.b12, 2,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400a32 0x48 (by decide +kernel) 3 (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400a32 0x48 (by decide +kernel) 3 (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a37 : GateEffectSite :=
  effect_400980 0x400a37, [0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00], 9, 12, 48, Img.Fn.f_400980.b12, 3,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x400a37 [0x66] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x400a37 [0x66] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a40 : GateEffectSite :=
  effect_400980 0x400a40, [0xba, 0x01, 0x00, 0x00, 0x00], 5, 13, 49, Img.Fn.f_400980.b13, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400a40 0xba (by decide +kernel) 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400a40 0xba (by decide +kernel) 0x1) tsc pf))

noncomputable def row400a45 : GateEffectSite :=
  effect_400980 0x400a45, [0x4c, 0x89, 0xf7], 3, 13, 50, Img.Fn.f_400980.b13, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400a45 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400a45 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a48 : GateEffectSite :=
  effect_400980 0x400a48, [0x48, 0x89, 0xde], 3, 13, 51, Img.Fn.f_400980.b13, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400a48 0x48 0xde (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400a48 0x48 0xde (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a50 : GateEffectSite :=
  effect_400980 0x400a50, [0x48, 0x83, 0xf8, 0xfc], 4, 14, 53, Img.Fn.f_400980.b14, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400a50 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400a50 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a56 : GateEffectSite :=
  effect_400980 0x400a56, [0x48, 0x83, 0xf8, 0x02], 4, 15, 55, Img.Fn.f_400980.b15, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400a56 0x48 0xf8 0x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400a56 0x48 0xf8 0x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a60 : GateEffectSite :=
  effect_400980 0x400a60, [0x48, 0x85, 0xc0], 3, 16, 57, Img.Fn.f_400980.b16, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400a60 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400a60 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a69 : GateEffectSite :=
  effect_400980 0x400a69, [0x4c, 0x89, 0xf7], 3, 17, 59, Img.Fn.f_400980.b17, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400a69 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400a69 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a71 : GateEffectSite :=
  effect_400980 0x400a71, [0x48, 0x85, 0xc0], 3, 18, 61, Img.Fn.f_400980.b18, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400a71 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400a71 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a7f : GateEffectSite :=
  effect_400980 0x400a7f, [0x48, 0x85, 0xc0], 3, 20, 64, Img.Fn.f_400980.b20, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400a7f 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400a7f 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a8d : GateEffectSite :=
  effect_400980 0x400a8d, [0x48, 0x83, 0xf8, 0xfc], 4, 22, 67, Img.Fn.f_400980.b22, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400a8d 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400a8d 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400a93 : GateEffectSite :=
  effect_400980 0x400a93, [0x48, 0x3d, 0xff, 0xff, 0xff, 0x7f], 6, 23, 69, Img.Fn.f_400980.b23, 2,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x400a93 0x48 0x7fffffff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x400a93 0x48 0x7fffffff (by decide +kernel)) tsc pf))

noncomputable def row400a9f : GateEffectSite :=
  effect_400980 0x400a9f, [0x49, 0x89, 0xc6], 3, 24, 71, Img.Fn.f_400980.b24, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400a9f 0x49 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400a9f 0x49 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400aa2 : GateEffectSite :=
  effect_400980 0x400aa2, [0xbf, 0x28, 0x23, 0x00, 0x00], 5, 24, 72, Img.Fn.f_400980.b24, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400aa2 0xbf (by decide +kernel) 0x2328) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400aa2 0xbf (by decide +kernel) 0x2328) tsc pf))

noncomputable def row400aac : GateEffectSite :=
  effect_400980 0x400aac, [0xa8, 0x01], 2, 25, 74, Img.Fn.f_400980.b25, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_al_imm8_effect_step 0x400aac 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_al_imm8_effect_exact 0x400aac 0x1) tsc pf))

noncomputable def row400ab4 : GateEffectSite :=
  effect_400980 0x400ab4, [0x48, 0x89, 0xd7], 3, 26, 76, Img.Fn.f_400980.b26, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400ab4 0x48 0xd7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400ab4 0x48 0xd7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400abc : GateEffectSite :=
  effect_400980 0x400abc, [0x84, 0xc0], 2, 27, 78, Img.Fn.f_400980.b27, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_effect_step 0x400abc 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_effect_exact 0x400abc 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ac4 : GateEffectSite :=
  effect_400980 0x400ac4, [0xbf, 0x88, 0x13, 0x00, 0x00], 5, 28, 80, Img.Fn.f_400980.b28, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400ac4 0xbf (by decide +kernel) 0x1388) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400ac4 0xbf (by decide +kernel) 0x1388) tsc pf))

noncomputable def row400ace : GateEffectSite :=
  effect_400980 0x400ace, [0x48, 0x83, 0xf8, 0x01], 4, 29, 82, Img.Fn.f_400980.b29, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400ace 0x48 0xf8 0x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400ace 0x48 0xf8 0x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ad8 : GateEffectSite :=
  effect_400980 0x400ad8, [0x49, 0x89, 0xd7], 3, 30, 84, Img.Fn.f_400980.b30, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400ad8 0x49 0xd7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400ad8 0x49 0xd7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400adb : GateEffectSite :=
  effect_400980 0x400adb, [0x4c, 0x89, 0x35, 0x26, 0xd5, 0x04, 0x00], 7, 30, 85, Img.Fn.f_400980.b30, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x400adb 0x4c (by decide +kernel) 6 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 9)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x400adb 0x4c (by decide +kernel) 6 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 9)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400ae2 : GateEffectSite :=
  effect_400980 0x400ae2, [0x48, 0x89, 0x15, 0x27, 0xd5, 0x04, 0x00], 7, 30, 86, Img.Fn.f_400980.b30, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x400ae2 0x48 (by decide +kernel) 2 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 10)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x400ae2 0x48 (by decide +kernel) 2 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 10)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400ae9 : GateEffectSite :=
  effect_400980 0x400ae9, [0x48, 0xc7, 0x05, 0x24, 0xd5, 0x04, 0x00, 0x05, 0x71, 0x40, 0x00], 11, 30, 87, Img.Fn.f_400980.b30, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400ae9 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 11)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x407105)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400ae9 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 11)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x407105)) tsc pf))

noncomputable def row400af4 : GateEffectSite :=
  effect_400980 0x400af4, [0x48, 0xc7, 0x05, 0x21, 0xd5, 0x04, 0x00, 0xfe, 0xff, 0x00, 0x00], 11, 30, 88, Img.Fn.f_400980.b30, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400af4 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 12)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xfffe)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400af4 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 12)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xfffe)) tsc pf))

noncomputable def row400aff : GateEffectSite :=
  effect_400980 0x400aff, [0x48, 0xc7, 0x05, 0x1e, 0xd5, 0x04, 0x00, 0xfe, 0xff, 0x00, 0x00], 11, 30, 89, Img.Fn.f_400980.b30, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400aff 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 13)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xfffe)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400aff 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 13)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xfffe)) tsc pf))

noncomputable def row400b0a : GateEffectSite :=
  effect_400980 0x400b0a, [0x48, 0xc7, 0x05, 0x1b, 0xd5, 0x04, 0x00, 0xf4, 0x9f, 0x07, 0x00], 11, 30, 90, Img.Fn.f_400980.b30, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b0a 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 14)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x79ff4)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b0a 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 14)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x79ff4)) tsc pf))

noncomputable def row400b15 : GateEffectSite :=
  effect_400980 0x400b15, [0x48, 0xc7, 0x05, 0x18, 0xd5, 0x04, 0x00, 0xe8, 0xa1, 0x07, 0x00], 11, 30, 91, Img.Fn.f_400980.b30, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b15 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 15)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x7a1e8)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b15 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 15)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x7a1e8)) tsc pf))

noncomputable def row400b20 : GateEffectSite :=
  effect_400980 0x400b20, [0xc7, 0x05, 0xb2, 0x05, 0x15, 0x00, 0xff, 0xff, 0xff, 0xff], 10, 30, 92, Img.Fn.f_400980.b30, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x400b20 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 16)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x400b20 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 16)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf))

noncomputable def row400b2a : GateEffectSite :=
  effect_400980 0x400b2a, [0x48, 0xc7, 0x05, 0x4b, 0x05, 0x05, 0x00, 0xff, 0xff, 0xff, 0xff], 11, 30, 93, Img.Fn.f_400980.b30, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b2a 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 17)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b2a 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 17)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf))

noncomputable def row400b35 : GateEffectSite :=
  effect_400980 0x400b35, [0x48, 0xc7, 0x05, 0x48, 0x05, 0x05, 0x00, 0xff, 0xff, 0xff, 0xff], 11, 30, 94, Img.Fn.f_400980.b30, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b35 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 18)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b35 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 18)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf))

noncomputable def row400b40 : GateEffectSite :=
  effect_400980 0x400b40, [0x48, 0xc7, 0x05, 0x45, 0x05, 0x05, 0x00, 0xff, 0xff, 0xff, 0xff], 11, 30, 95, Img.Fn.f_400980.b30, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b40 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 19)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b40 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 19)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf))

noncomputable def row400b4b : GateEffectSite :=
  effect_400980 0x400b4b, [0x48, 0xc7, 0x05, 0x42, 0x05, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00], 11, 30, 96, Img.Fn.f_400980.b30, 13,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b4b 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 20)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b4b 0x48 (by decide +kernel) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 20)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400b56 : GateEffectSite :=
  effect_400980 0x400b56, [0xc6, 0x05, 0xa4, 0xd4, 0x04, 0x00, 0x01], 7, 30, 97, Img.Fn.f_400980.b30, 14,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400b56 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 21)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400b56 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 21)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1)) tsc pf))

noncomputable def row400b5d : GateEffectSite :=
  effect_400980 0x400b5d, [0x48, 0xc7, 0x44, 0x24, 0x08, 0x00, 0x00, 0x00, 0x00], 9, 31, 98, Img.Fn.f_400980.b31, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x400b5d 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x400b5d 0x48 (by decide +kernel) (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400b66 : GateEffectSite :=
  effect_400980 0x400b66, [0x49, 0x89, 0xdc], 3, 31, 99, Img.Fn.f_400980.b31, 2,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400b66 0x49 0xdc (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400b66 0x49 0xdc (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b69 : GateEffectSite :=
  effect_400980 0x400b69, [0x41, 0xbd, 0x08, 0x00, 0x00, 0x00], 6, 31, 100, Img.Fn.f_400980.b31, 4,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_rex_effect_step 0x400b69 0x41 0xbd (by decide +kernel) (by decide +kernel) 0x8) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_rex_effect_exact 0x400b69 0x41 0xbd (by decide +kernel) (by decide +kernel) 0x8) tsc pf))

noncomputable def row400b6f : GateEffectSite :=
  effect_400980 0x400b6f, [0x90], 1, 31, 101, Img.Fn.f_400980.b31, 5,
    (fun tsc pf => (StepEffectAt.of_model (nop_effect_step 0x400b6f) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_effect_exact 0x400b6f) tsc pf))

noncomputable def row400b70 : GateEffectSite :=
  effect_400980 0x400b70, [0x4c, 0x89, 0xff], 3, 32, 102, Img.Fn.f_400980.b32, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400b70 0x4c 0xff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400b70 0x4c 0xff (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b73 : GateEffectSite :=
  effect_400980 0x400b73, [0x4c, 0x89, 0xe6], 3, 32, 103, Img.Fn.f_400980.b32, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400b73 0x4c 0xe6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400b73 0x4c 0xe6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b76 : GateEffectSite :=
  effect_400980 0x400b76, [0x4c, 0x89, 0xea], 3, 32, 104, Img.Fn.f_400980.b32, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400b76 0x4c 0xea (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400b76 0x4c 0xea (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b7e : GateEffectSite :=
  effect_400980 0x400b7e, [0x48, 0x83, 0xf8, 0xfc], 4, 33, 106, Img.Fn.f_400980.b33, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400b7e 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400b7e 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b84 : GateEffectSite :=
  effect_400980 0x400b84, [0x48, 0x85, 0xc0], 3, 34, 108, Img.Fn.f_400980.b34, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400b84 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400b84 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b8d : GateEffectSite :=
  effect_400980 0x400b8d, [0x49, 0x39, 0xc5], 3, 35, 110, Img.Fn.f_400980.b35, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x400b8d 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x400b8d 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b96 : GateEffectSite :=
  effect_400980 0x400b96, [0x49, 0x01, 0xc4], 3, 36, 112, Img.Fn.f_400980.b36, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x400b96 0x49 0xc4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x400b96 0x49 0xc4 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b99 : GateEffectSite :=
  effect_400980 0x400b99, [0x49, 0x29, 0xc5], 3, 36, 113, Img.Fn.f_400980.b36, 4,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x400b99 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x400b99 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400b9e : GateEffectSite :=
  effect_400980 0x400b9e, [0x0f, 0xb6, 0x44, 0x24, 0x0a], 5, 37, 115, Img.Fn.f_400980.b37, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data 0x400b9e 0 (.sib 4 none 0 (.d8 0xa)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data 0x400b9e 0 (.sib 4 none 0 (.d8 0xa)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400ba3 : GateEffectSite :=
  effect_400980 0x400ba3, [0xc1, 0xe0, 0x10], 3, 37, 116, Img.Fn.f_400980.b37, 3,
    (fun tsc pf => (StepEffectAt.of_model (shl_r32_imm8_effect_step 0x400ba3 0xe0 0x10 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shl_r32_imm8_effect_exact 0x400ba3 0xe0 0x10 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ba6 : GateEffectSite :=
  effect_400980 0x400ba6, [0x0f, 0xb7, 0x4c, 0x24, 0x08], 5, 37, 117, Img.Fn.f_400980.b37, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m16_effect_step_data 0x400ba6 1 (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m16_effect_exact_data 0x400ba6 1 (.sib 4 none 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400bab : GateEffectSite :=
  effect_400980 0x400bab, [0x09, 0xc1], 2, 37, 118, Img.Fn.f_400980.b37, 7,
    (fun tsc pf => (StepEffectAt.of_model (or_r32_r32_effect_step 0x400bab 0xc1 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (or_r32_r32_effect_exact 0x400bab 0xc1 (by decide +kernel)) tsc pf))

noncomputable def row400bad : GateEffectSite :=
  effect_400980 0x400bad, [0x81, 0xf9, 0x5a, 0x47, 0x31, 0x00], 6, 37, 119, Img.Fn.f_400980.b37, 9,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step 0x400bad 0xf9 0x31475a (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact 0x400bad 0xf9 0x31475a (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400bb9 : GateEffectSite :=
  effect_400980 0x400bb9, [0x8b, 0x44, 0x24, 0x0c], 4, 38, 121, Img.Fn.f_400980.b38, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r32_m32_low_effect_step_data 0x400bb9 0 (.sib 4 none 0 (.d8 0xc)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r32_m32_low_effect_exact_data 0x400bb9 0 (.sib 4 none 0 (.d8 0xc)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400bbd : GateEffectSite :=
  effect_400980 0x400bbd, [0x89, 0x44, 0x24, 0x04], 4, 38, 122, Img.Fn.f_400980.b38, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data 0x400bbd 0 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data 0x400bbd 0 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400bc1 : GateEffectSite :=
  effect_400980 0x400bc1, [0x41, 0x89, 0xc6], 3, 38, 123, Img.Fn.f_400980.b38, 4,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x400bc1 0x41 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x400bc1 0x41 0xc6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400bc4 : GateEffectSite :=
  effect_400980 0x400bc4, [0x41, 0x0f, 0xce], 3, 38, 124, Img.Fn.f_400980.b38, 6,
    (fun tsc pf => (StepEffectAt.of_model (bswap_r32_rex_effect_step 0x400bc4 0x41 (by decide +kernel) 0xce (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (bswap_r32_rex_effect_exact 0x400bc4 0x41 (by decide +kernel) 0xce (by decide +kernel)) tsc pf))

noncomputable def row400bc7 : GateEffectSite :=
  effect_400980 0x400bc7, [0x44, 0x0f, 0xb6, 0x64, 0x24, 0x0b], 6, 38, 125, Img.Fn.f_400980.b38, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_rex_effect_step_data 0x400bc7 0x44 (by decide +kernel) 4 (.sib 4 none 0 (.d8 0xb)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_rex_effect_exact_data 0x400bc7 0x44 (by decide +kernel) 4 (.sib 4 none 0 (.d8 0xb)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400bcd : GateEffectSite :=
  effect_400980 0x400bcd, [0x41, 0x8d, 0x44, 0x24, 0xff], 5, 38, 126, Img.Fn.f_400980.b38, 10,
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step 0x400bcd 0x41 (by decide +kernel) 0 (.sib 12 none 0 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact 0x400bcd 0x41 (by decide +kernel) 0 (.sib 12 none 0 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400bd2 : GateEffectSite :=
  effect_400980 0x400bd2, [0x83, 0xf8, 0x05], 3, 38, 127, Img.Fn.f_400980.b38, 13,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x400bd2 0xf8 0x5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x400bd2 0xf8 0x5 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400bde : GateEffectSite :=
  effect_400980 0x400bde, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x00, 0x00, 0x20], 8, 40, 130, Img.Fn.f_400980.b40, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400bde (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x20000000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400bde (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x20000000)) tsc pf))

noncomputable def row400bf1 : GateEffectSite :=
  effect_400980 0x400bf1, [0x41, 0x8d, 0x84, 0x24, 0x7f, 0xff, 0xff, 0xff], 8, 42, 133, Img.Fn.f_400980.b42, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r32_rex_effect_step 0x400bf1 0x41 (by decide +kernel) 0 (.sib 12 none 0 (.d32 0xffffff7f)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r32_rex_effect_exact 0x400bf1 0x41 (by decide +kernel) 0 (.sib 12 none 0 (.d32 0xffffff7f)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400bf9 : GateEffectSite :=
  effect_400980 0x400bf9, [0x83, 0xf8, 0x04], 3, 42, 134, Img.Fn.f_400980.b42, 4,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x400bf9 0xf8 0x4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x400bf9 0xf8 0x4 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400c09 : GateEffectSite :=
  effect_400980 0x400c09, [0x41, 0x81, 0xfe, 0x01, 0x30, 0x00, 0x00], 7, 44, 137, Img.Fn.f_400980.b44, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_rex_effect_step 0x400c09 0x41 0xfe 0x3001 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_rex_effect_exact 0x400c09 0x41 0xfe 0x3001 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400c1b : GateEffectSite :=
  effect_400980 0x400c1b, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x00, 0x00, 0x1b], 8, 46, 140, Img.Fn.f_400980.b46, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400c1b (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1b000000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400c1b (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1b000000)) tsc pf))

noncomputable def row400c2e : GateEffectSite :=
  effect_400980 0x400c2e, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x00, 0x04, 0x18], 8, 48, 143, Img.Fn.f_400980.b48, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400c2e (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x18040000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400c2e (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x18040000)) tsc pf))

noncomputable def row400c41 : GateEffectSite :=
  effect_400980 0x400c41, [0x80, 0x3d, 0x98, 0x04, 0x15, 0x00, 0x02], 7, 50, 146, Img.Fn.f_400980.b50, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data 0x400c41 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 23)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x2)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data 0x400c41 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 23)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x2)) tsc pf))

noncomputable def row400c4a : GateEffectSite :=
  effect_400980 0x400c4a, [0x81, 0x3d, 0x84, 0x04, 0x15, 0x00, 0xac, 0x1a, 0x00, 0x00], 10, 51, 148, Img.Fn.f_400980.b51, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400c4a (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 24)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1aac)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400c4a (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 24)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x1aac)) tsc pf))

noncomputable def row400c54 : GateEffectSite :=
  effect_400980 0x400c54, [0xb8, 0x10, 0x00, 0x10, 0x00], 5, 51, 149, Img.Fn.f_400980.b51, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400c54 0xb8 (by decide +kernel) 0x100010) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400c54 0xb8 (by decide +kernel) 0x100010) tsc pf))

noncomputable def row400c59 : GateEffectSite :=
  effect_400980 0x400c59, [0xb9, 0x10, 0x41, 0x0a, 0x00], 5, 51, 150, Img.Fn.f_400980.b51, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400c59 0xb9 (by decide +kernel) 0xa4110) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400c59 0xb9 (by decide +kernel) 0xa4110) tsc pf))

noncomputable def row400c5e : GateEffectSite :=
  effect_400980 0x400c5e, [0x48, 0x0f, 0x44, 0xc1], 4, 51, 151, Img.Fn.f_400980.b51, 7,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r64_r64_effect_step 0x400c5e 4 0x48 (by decide +kernel) 0xc1 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r64_r64_effect_exact 0x400c5e 4 0x48 (by decide +kernel) 0xc1 (by decide +kernel) c)) tsc pf))

noncomputable def row400c62 : GateEffectSite :=
  effect_400980 0x400c62, [0x44, 0x39, 0xf0], 3, 51, 152, Img.Fn.f_400980.b51, 9,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_r32_rex_effect_step 0x400c62 0x44 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_r32_rex_effect_exact 0x400c62 0x44 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400c6c : GateEffectSite :=
  effect_400980 0x400c6c, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x00, 0x00, 0x61], 8, 53, 155, Img.Fn.f_400980.b53, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400c6c (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x61000000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400c6c (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x61000000)) tsc pf))

noncomputable def row400c7b : GateEffectSite :=
  effect_400980 0x400c7b, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x00, 0x36, 0x39], 8, 55, 158, Img.Fn.f_400980.b55, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400c7b (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x39360000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400c7b (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x39360000)) tsc pf))

noncomputable def row400c8a : GateEffectSite :=
  effect_400980 0x400c8a, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x00, 0x00, 0x15], 8, 57, 161, Img.Fn.f_400980.b57, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400c8a (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x15000000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400c8a (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x15000000)) tsc pf))

noncomputable def row400c99 : GateEffectSite :=
  effect_400980 0x400c99, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 59, 164, Img.Fn.f_400980.b59, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x400c99 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x400c99 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400ca5 : GateEffectSite :=
  effect_400980 0x400ca5, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x0a, 0x41, 0x10], 8, 61, 167, Img.Fn.f_400980.b61, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400ca5 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x10410a00)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400ca5 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x10410a00)) tsc pf))

noncomputable def row400caf : GateEffectSite :=
  effect_400980 0x400caf, [0x81, 0x7c, 0x24, 0x04, 0x00, 0x10, 0x00, 0x10], 8, 62, 169, Img.Fn.f_400980.b62, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm32_effect_step_data 0x400caf (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x10001000)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm32_effect_exact_data 0x400caf (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x10001000)) tsc pf))

noncomputable def row400cbd : GateEffectSite :=
  effect_400980 0x400cbd, [0x41, 0x81, 0xfe, 0x11, 0x00, 0x10, 0x00], 7, 63, 171, Img.Fn.f_400980.b63, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_rex_effect_step 0x400cbd 0x41 0xfe 0x100011 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_rex_effect_exact 0x400cbd 0x41 0xfe 0x100011 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400cca : GateEffectSite :=
  effect_400980 0x400cca, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 64, 173, Img.Fn.f_400980.b64, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x400cca (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x400cca (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400cd1 : GateEffectSite :=
  effect_400980 0x400cd1, [0x4c, 0x8b, 0x2d, 0x38, 0xd3, 0x04, 0x00], 7, 65, 175, Img.Fn.f_400980.b65, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400cd1 0x4c (by decide +kernel) 5 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 25)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400cd1 0x4c (by decide +kernel) 5 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 25)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400cd8 : GateEffectSite :=
  effect_400980 0x400cd8, [0x48, 0xc7, 0xc5, 0xc0, 0x10, 0x45, 0x00], 7, 65, 176, Img.Fn.f_400980.b65, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400cd8 0x48 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400cd8 0x48 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

noncomputable def row400cdf : GateEffectSite :=
  effect_400980 0x400cdf, [0x4d, 0x89, 0xf7], 3, 65, 177, Img.Fn.f_400980.b65, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400cdf 0x4d 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400cdf 0x4d 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ce2 : GateEffectSite :=
  effect_400980 0x400ce2, [0x4c, 0x89, 0xef], 3, 66, 178, Img.Fn.f_400980.b66, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400ce2 0x4c 0xef (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400ce2 0x4c 0xef (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ce5 : GateEffectSite :=
  effect_400980 0x400ce5, [0x48, 0x89, 0xee], 3, 66, 179, Img.Fn.f_400980.b66, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400ce5 0x48 0xee (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400ce5 0x48 0xee (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ce8 : GateEffectSite :=
  effect_400980 0x400ce8, [0x4c, 0x89, 0xfa], 3, 66, 180, Img.Fn.f_400980.b66, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400ce8 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400ce8 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400cf0 : GateEffectSite :=
  effect_400980 0x400cf0, [0x48, 0x83, 0xf8, 0xfc], 4, 67, 182, Img.Fn.f_400980.b67, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400cf0 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400cf0 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400cf6 : GateEffectSite :=
  effect_400980 0x400cf6, [0x48, 0x85, 0xc0], 3, 68, 184, Img.Fn.f_400980.b68, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400cf6 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400cf6 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400cff : GateEffectSite :=
  effect_400980 0x400cff, [0x49, 0x39, 0xc7], 3, 69, 186, Img.Fn.f_400980.b69, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x400cff 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x400cff 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d08 : GateEffectSite :=
  effect_400980 0x400d08, [0x48, 0x01, 0xc5], 3, 70, 188, Img.Fn.f_400980.b70, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x400d08 0x48 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x400d08 0x48 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d0b : GateEffectSite :=
  effect_400980 0x400d0b, [0x49, 0x29, 0xc7], 3, 70, 189, Img.Fn.f_400980.b70, 4,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x400d0b 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x400d0b 0x49 0xc7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d10 : GateEffectSite :=
  effect_400980 0x400d10, [0x0f, 0xb6, 0x05, 0xc9, 0x03, 0x15, 0x00], 7, 71, 191, Img.Fn.f_400980.b71, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data 0x400d10 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data 0x400d10 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 27)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400d17 : GateEffectSite :=
  effect_400980 0x400d17, [0x48, 0x83, 0xf8, 0x03], 4, 71, 192, Img.Fn.f_400980.b71, 4,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400d17 0x48 0xf8 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400d17 0x48 0xf8 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d28 : GateEffectSite :=
  effect_400980 0x400d28, [0x41, 0x83, 0xfc, 0x01], 4, 73, 195, Img.Fn.f_400980.b73, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400d28 0x41 0xfc 0x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400d28 0x41 0xfc 0x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d32 : GateEffectSite :=
  effect_400980 0x400d32, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 74, 197, Img.Fn.f_400980.b74, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400d32 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400d32 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

noncomputable def row400d39 : GateEffectSite :=
  effect_400980 0x400d39, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 74, 198, Img.Fn.f_400980.b74, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400d39 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400d39 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

noncomputable def row400d40 : GateEffectSite :=
  effect_400980 0x400d40, [0xba, 0x01, 0x00, 0x00, 0x00], 5, 74, 199, Img.Fn.f_400980.b74, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400d40 0xba (by decide +kernel) 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400d40 0xba (by decide +kernel) 0x1) tsc pf))

noncomputable def row400d45 : GateEffectSite :=
  effect_400980 0x400d45, [0x4c, 0x89, 0xf1], 3, 74, 200, Img.Fn.f_400980.b74, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400d45 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400d45 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d4d : GateEffectSite :=
  effect_400980 0x400d4d, [0x48, 0x85, 0xc0], 3, 75, 202, Img.Fn.f_400980.b75, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400d4d 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400d4d 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d56 : GateEffectSite :=
  effect_400980 0x400d56, [0xc7, 0x05, 0x81, 0x03, 0x15, 0x00, 0x5a, 0x47, 0x31, 0x81], 10, 76, 204, Img.Fn.f_400980.b76, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x400d56 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 29)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x8131475a)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x400d56 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 29)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x8131475a)) tsc pf))

noncomputable def row400d60 : GateEffectSite :=
  effect_400980 0x400d60, [0x89, 0xc1], 2, 76, 205, Img.Fn.f_400980.b76, 2,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step 0x400d60 0xc1 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact 0x400d60 0xc1 (by decide +kernel)) tsc pf))

noncomputable def row400d62 : GateEffectSite :=
  effect_400980 0x400d62, [0x0f, 0xc9], 2, 76, 206, Img.Fn.f_400980.b76, 4,
    (fun tsc pf => (StepEffectAt.of_model (bswap_r32_effect_step 0x400d62 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (bswap_r32_effect_exact 0x400d62 0xc9 (by decide +kernel)) tsc pf))

noncomputable def row400d64 : GateEffectSite :=
  effect_400980 0x400d64, [0x89, 0x0d, 0x7b, 0x03, 0x15, 0x00], 6, 76, 207, Img.Fn.f_400980.b76, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data 0x400d64 1 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 30)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data 0x400d64 1 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 30)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400d6a : GateEffectSite :=
  effect_400980 0x400d6a, [0x4c, 0x8d, 0x78, 0x08], 4, 76, 208, Img.Fn.f_400980.b76, 7,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400d6a 0x4c (by decide +kernel) 7 (.base 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400d6a 0x4c (by decide +kernel) 7 (.base 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d6e : GateEffectSite :=
  effect_400980 0x400d6e, [0x48, 0x3d, 0x3a, 0x36, 0x00, 0x00], 6, 76, 209, Img.Fn.f_400980.b76, 9,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x400d6e 0x48 0x363a (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x400d6e 0x48 0x363a (by decide +kernel)) tsc pf))

noncomputable def row400d7a : GateEffectSite :=
  effect_400980 0x400d7a, [0x48, 0x8b, 0x3d, 0x8f, 0xd2, 0x04, 0x00], 7, 77, 211, Img.Fn.f_400980.b77, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400d7a 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 31)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400d7a 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 31)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400d81 : GateEffectSite :=
  effect_400980 0x400d81, [0x48, 0xc7, 0xc6, 0xe1, 0x10, 0x55, 0x00], 7, 77, 212, Img.Fn.f_400980.b77, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400d81 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400d81 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

noncomputable def row400d88 : GateEffectSite :=
  effect_400980 0x400d88, [0x4c, 0x89, 0xfa], 3, 77, 213, Img.Fn.f_400980.b77, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400d88 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400d88 0x4c 0xfa (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d90 : GateEffectSite :=
  effect_400980 0x400d90, [0x4c, 0x39, 0xf8], 3, 78, 215, Img.Fn.f_400980.b78, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x400d90 0x4c 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x400d90 0x4c 0xf8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400d9e : GateEffectSite :=
  effect_400980 0x400d9e, [0x41, 0x83, 0xfc, 0x03], 4, 80, 218, Img.Fn.f_400980.b80, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400d9e 0x41 0xfc 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400d9e 0x41 0xfc 0x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400da8 : GateEffectSite :=
  effect_400980 0x400da8, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 81, 220, Img.Fn.f_400980.b81, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400da8 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400da8 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

noncomputable def row400daf : GateEffectSite :=
  effect_400980 0x400daf, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 81, 221, Img.Fn.f_400980.b81, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400daf 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400daf 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

noncomputable def row400db6 : GateEffectSite :=
  effect_400980 0x400db6, [0xba, 0x03, 0x00, 0x00, 0x00], 5, 81, 222, Img.Fn.f_400980.b81, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400db6 0xba (by decide +kernel) 0x3) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400db6 0xba (by decide +kernel) 0x3) tsc pf))

noncomputable def row400dbb : GateEffectSite :=
  effect_400980 0x400dbb, [0x4c, 0x89, 0xf1], 3, 81, 223, Img.Fn.f_400980.b81, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400dbb 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400dbb 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400dc3 : GateEffectSite :=
  effect_400980 0x400dc3, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 82, 225, Img.Fn.f_400980.b82, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x400dc3 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x400dc3 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400dca : GateEffectSite :=
  effect_400980 0x400dca, [0x4c, 0x89, 0xf2], 3, 83, 227, Img.Fn.f_400980.b83, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400dca 0x4c 0xf2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400dca 0x4c 0xf2 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400dcd : GateEffectSite :=
  effect_400980 0x400dcd, [0x48, 0xc7, 0xc1, 0xc0, 0x10, 0x45, 0x00], 7, 83, 228, Img.Fn.f_400980.b83, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400dcd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400dcd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

noncomputable def row400dd4 : GateEffectSite :=
  effect_400980 0x400dd4, [0x48, 0x83, 0xe2, 0x07], 4, 83, 229, Img.Fn.f_400980.b83, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x400dd4 0x48 0xe2 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x400dd4 0x48 0xe2 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400dda : GateEffectSite :=
  effect_400980 0x400dda, [0xc6, 0x01, 0x00], 3, 84, 231, Img.Fn.f_400980.b84, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400dda (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400dda (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400ddd : GateEffectSite :=
  effect_400980 0x400ddd, [0x48, 0xff, 0xc1], 3, 84, 232, Img.Fn.f_400980.b84, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x400ddd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x400ddd 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400de0 : GateEffectSite :=
  effect_400980 0x400de0, [0x48, 0xff, 0xca], 3, 84, 233, Img.Fn.f_400980.b84, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x400de0 0x48 0xca (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x400de0 0x48 0xca (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400de5 : GateEffectSite :=
  effect_400980 0x400de5, [0x41, 0x83, 0xfe, 0x08], 4, 85, 235, Img.Fn.f_400980.b85, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400de5 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400de5 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400deb : GateEffectSite :=
  effect_400980 0x400deb, [0x49, 0x8d, 0x96, 0xc0, 0x10, 0x45, 0x00], 7, 86, 237, Img.Fn.f_400980.b86, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400deb 0x49 (by decide +kernel) 2 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400deb 0x49 (by decide +kernel) 2 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400df2 : GateEffectSite :=
  effect_400980 0x400df2, [0xc6, 0x01, 0x00], 3, 87, 238, Img.Fn.f_400980.b87, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400df2 (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400df2 (.base 1 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400df5 : GateEffectSite :=
  effect_400980 0x400df5, [0xc6, 0x41, 0x01, 0x00], 4, 87, 239, Img.Fn.f_400980.b87, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400df5 (.base 1 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400df5 (.base 1 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400df9 : GateEffectSite :=
  effect_400980 0x400df9, [0xc6, 0x41, 0x02, 0x00], 4, 87, 240, Img.Fn.f_400980.b87, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400df9 (.base 1 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400df9 (.base 1 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400dfd : GateEffectSite :=
  effect_400980 0x400dfd, [0xc6, 0x41, 0x03, 0x00], 4, 87, 241, Img.Fn.f_400980.b87, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400dfd (.base 1 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400dfd (.base 1 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400e01 : GateEffectSite :=
  effect_400980 0x400e01, [0xc6, 0x41, 0x04, 0x00], 4, 87, 242, Img.Fn.f_400980.b87, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e01 (.base 1 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e01 (.base 1 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400e05 : GateEffectSite :=
  effect_400980 0x400e05, [0xc6, 0x41, 0x05, 0x00], 4, 87, 243, Img.Fn.f_400980.b87, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e05 (.base 1 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e05 (.base 1 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400e09 : GateEffectSite :=
  effect_400980 0x400e09, [0xc6, 0x41, 0x06, 0x00], 4, 87, 244, Img.Fn.f_400980.b87, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e09 (.base 1 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e09 (.base 1 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400e0d : GateEffectSite :=
  effect_400980 0x400e0d, [0xc6, 0x41, 0x07, 0x00], 4, 87, 245, Img.Fn.f_400980.b87, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400e0d (.base 1 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400e0d (.base 1 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400e11 : GateEffectSite :=
  effect_400980 0x400e11, [0x48, 0x83, 0xc1, 0x08], 4, 87, 246, Img.Fn.f_400980.b87, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x400e11 0x48 0xc1 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x400e11 0x48 0xc1 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e15 : GateEffectSite :=
  effect_400980 0x400e15, [0x48, 0x39, 0xd1], 3, 87, 247, Img.Fn.f_400980.b87, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x400e15 0x48 0xd1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x400e15 0x48 0xd1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e1a : GateEffectSite :=
  effect_400980 0x400e1a, [0x48, 0x85, 0xc0], 3, 88, 249, Img.Fn.f_400980.b88, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400e1a 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400e1a 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e23 : GateEffectSite :=
  effect_400980 0x400e23, [0x80, 0x3d, 0xb6, 0x02, 0x15, 0x00, 0x03], 7, 89, 251, Img.Fn.f_400980.b89, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m8_imm8_effect_step_data 0x400e23 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x3)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m8_imm8_effect_exact_data 0x400e23 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 34)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x3)) tsc pf))

noncomputable def row400e30 : GateEffectSite :=
  effect_400980 0x400e30, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 90, 253, Img.Fn.f_400980.b90, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400e30 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400e30 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

noncomputable def row400e37 : GateEffectSite :=
  effect_400980 0x400e37, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 90, 254, Img.Fn.f_400980.b90, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400e37 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400e37 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

noncomputable def row400e3e : GateEffectSite :=
  effect_400980 0x400e3e, [0xba, 0x85, 0x00, 0x00, 0x00], 5, 90, 255, Img.Fn.f_400980.b90, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400e3e 0xba (by decide +kernel) 0x85) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400e3e 0xba (by decide +kernel) 0x85) tsc pf))

noncomputable def row400e43 : GateEffectSite :=
  effect_400980 0x400e43, [0x31, 0xc9], 2, 90, 256, Img.Fn.f_400980.b90, 7,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400e43 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400e43 0xc9 (by decide +kernel)) tsc pf))

noncomputable def row400e4a : GateEffectSite :=
  effect_400980 0x400e4a, [0x48, 0x85, 0xc0], 3, 91, 258, Img.Fn.f_400980.b91, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400e4a 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400e4a 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e53 : GateEffectSite :=
  effect_400980 0x400e53, [0x48, 0x8b, 0x3d, 0xb6, 0xd1, 0x04, 0x00], 7, 92, 260, Img.Fn.f_400980.b92, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400e53 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 36)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400e53 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 36)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400e5a : GateEffectSite :=
  effect_400980 0x400e5a, [0xba, 0x1d, 0x00, 0x00, 0x00], 5, 92, 261, Img.Fn.f_400980.b92, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400e5a 0xba (by decide +kernel) 0x1d) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400e5a 0xba (by decide +kernel) 0x1d) tsc pf))

noncomputable def row400e5f : GateEffectSite :=
  effect_400980 0x400e5f, [0x48, 0xc7, 0xc6, 0xe1, 0x10, 0x55, 0x00], 7, 92, 262, Img.Fn.f_400980.b92, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400e5f 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400e5f 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

noncomputable def row400e6b : GateEffectSite :=
  effect_400980 0x400e6b, [0x48, 0x83, 0xf8, 0x1d], 4, 93, 264, Img.Fn.f_400980.b93, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400e6b 0x48 0xf8 0x1d (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400e6b 0x48 0xf8 0x1d (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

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

noncomputable def row400e90 : GateEffectSite :=
  effect_400980 0x400e90, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 96, 272, Img.Fn.f_400980.b96, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400e90 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400e90 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

noncomputable def row400e97 : GateEffectSite :=
  effect_400980 0x400e97, [0x44, 0x89, 0xe2], 3, 96, 273, Img.Fn.f_400980.b96, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x400e97 0x44 0xe2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x400e97 0x44 0xe2 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400e9a : GateEffectSite :=
  effect_400980 0x400e9a, [0x4c, 0x89, 0xf1], 3, 96, 274, Img.Fn.f_400980.b96, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400e9a 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400e9a 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ea2 : GateEffectSite :=
  effect_400980 0x400ea2, [0x48, 0x85, 0xc0], 3, 97, 276, Img.Fn.f_400980.b97, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400ea2 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400ea2 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400eab : GateEffectSite :=
  effect_400980 0x400eab, [0x41, 0x83, 0xfc, 0x06], 4, 98, 278, Img.Fn.f_400980.b98, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400eab 0x41 0xfc 0x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400eab 0x41 0xfc 0x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400eb5 : GateEffectSite :=
  effect_400980 0x400eb5, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 99, 280, Img.Fn.f_400980.b99, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400eb5 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400eb5 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

noncomputable def row400ebc : GateEffectSite :=
  effect_400980 0x400ebc, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 99, 281, Img.Fn.f_400980.b99, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400ebc 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400ebc 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

noncomputable def row400ec3 : GateEffectSite :=
  effect_400980 0x400ec3, [0xba, 0x82, 0x00, 0x00, 0x00], 5, 99, 282, Img.Fn.f_400980.b99, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400ec3 0xba (by decide +kernel) 0x82) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400ec3 0xba (by decide +kernel) 0x82) tsc pf))

noncomputable def row400ec8 : GateEffectSite :=
  effect_400980 0x400ec8, [0x31, 0xc9], 2, 99, 283, Img.Fn.f_400980.b99, 7,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400ec8 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400ec8 0xc9 (by decide +kernel)) tsc pf))

noncomputable def row400ecf : GateEffectSite :=
  effect_400980 0x400ecf, [0x48, 0x85, 0xc0], 3, 100, 285, Img.Fn.f_400980.b100, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400ecf 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400ecf 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ed8 : GateEffectSite :=
  effect_400980 0x400ed8, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 101, 287, Img.Fn.f_400980.b101, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x400ed8 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x400ed8 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400edf : GateEffectSite :=
  effect_400980 0x400edf, [0x4c, 0x89, 0xf1], 3, 102, 289, Img.Fn.f_400980.b102, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400edf 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400edf 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ee2 : GateEffectSite :=
  effect_400980 0x400ee2, [0x48, 0xc7, 0xc0, 0xc0, 0x10, 0x45, 0x00], 7, 102, 290, Img.Fn.f_400980.b102, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400ee2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400ee2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

noncomputable def row400ee9 : GateEffectSite :=
  effect_400980 0x400ee9, [0x48, 0x83, 0xe1, 0x07], 4, 102, 291, Img.Fn.f_400980.b102, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x400ee9 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x400ee9 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400eef : GateEffectSite :=
  effect_400980 0x400eef, [0xc6, 0x00, 0x00], 3, 103, 293, Img.Fn.f_400980.b103, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400eef (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400eef (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400ef2 : GateEffectSite :=
  effect_400980 0x400ef2, [0x48, 0xff, 0xc0], 3, 103, 294, Img.Fn.f_400980.b103, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x400ef2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x400ef2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400ef5 : GateEffectSite :=
  effect_400980 0x400ef5, [0x48, 0xff, 0xc9], 3, 103, 295, Img.Fn.f_400980.b103, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x400ef5 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x400ef5 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400efa : GateEffectSite :=
  effect_400980 0x400efa, [0x41, 0x83, 0xfe, 0x08], 4, 104, 297, Img.Fn.f_400980.b104, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400efa 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400efa 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f00 : GateEffectSite :=
  effect_400980 0x400f00, [0x49, 0x8d, 0x8e, 0xc0, 0x10, 0x45, 0x00], 7, 105, 299, Img.Fn.f_400980.b105, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400f00 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400f00 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

theorem step_prologue {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (hProl :
      (s.RIP = 0x400980 ∧ s.regValue .rsp = 0x44bff8) ∨
      (s.RIP = 0x400981 ∧ s.regValue .rsp = 0x44bff0) ∨
      (s.RIP = 0x400983 ∧ s.regValue .rsp = 0x44bfe8) ∨
      (s.RIP = 0x400985 ∧ s.regValue .rsp = 0x44bfe0) ∨
      (s.RIP = 0x400987 ∧ s.regValue .rsp = 0x44bfd8) ∨
      (s.RIP = 0x400989 ∧ s.regValue .rsp = 0x44bfd0) ∨
      (s.RIP = 0x40098a ∧ s.regValue .rsp = 0x44bfc8)) :
    Control.selected u ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧
      ((u.RIP = 0x400981 ∧ u.regValue .rsp = 0x44bff0) ∨
       (u.RIP = 0x400983 ∧ u.regValue .rsp = 0x44bfe8) ∨
       (u.RIP = 0x400985 ∧ u.regValue .rsp = 0x44bfe0) ∨
       (u.RIP = 0x400987 ∧ u.regValue .rsp = 0x44bfd8) ∨
       (u.RIP = 0x400989 ∧ u.regValue .rsp = 0x44bfd0) ∨
       (u.RIP = 0x40098a ∧ u.regValue .rsp = 0x44bfc8) ∨
       (u.RIP = 0x40098e ∧ u.regValue .rsp = 0x44bfa0)) := by
  rcases hProl with ⟨pc, sp⟩ | ⟨pc, sp⟩ | ⟨pc, sp⟩ | ⟨pc, sp⟩ | ⟨pc, sp⟩ | ⟨pc, sp⟩ | ⟨pc, sp⟩
  · obtain ⟨holds, ext⟩ := row400980.step m active pc step
    have spU : u.regValue .rsp = 0x44bff0 := by
      have hw := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inl ⟨holds.rip, spU⟩⟩
  · obtain ⟨holds, ext⟩ := row400981.step m active pc step
    have spU : u.regValue .rsp = 0x44bfe8 := by
      have hw := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inr (.inl ⟨holds.rip, spU⟩)⟩
  · obtain ⟨holds, ext⟩ := row400983.step m active pc step
    have spU : u.regValue .rsp = 0x44bfe0 := by
      have hw := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inr (.inr (.inl ⟨holds.rip, spU⟩))⟩
  · obtain ⟨holds, ext⟩ := row400985.step m active pc step
    have spU : u.regValue .rsp = 0x44bfd8 := by
      have hw := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inr (.inr (.inr (.inl ⟨holds.rip, spU⟩)))⟩
  · obtain ⟨holds, ext⟩ := row400987.step m active pc step
    have spU : u.regValue .rsp = 0x44bfd0 := by
      have hw := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inr (.inr (.inr (.inr (.inl ⟨holds.rip, spU⟩))))⟩
  · obtain ⟨holds, ext⟩ := row400989.step m active pc step
    have spU : u.regValue .rsp = 0x44bfc8 := by
      have hw := holds.writes.1; change u.regValue .rsp = s.regValue .rsp - 8 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inr (.inr (.inr (.inr (.inr (.inl ⟨holds.rip, spU⟩)))))⟩
  · obtain ⟨holds, ext⟩ := row40098a.step m active pc step
    have spU : u.regValue .rsp = 0x44bfa0 := by
      have hw := holds.writes; change u.regValue .rsp = s.regValue .rsp - 0x28 at hw; rw [hw, sp]; decide
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), .inr (.inr (.inr (.inr (.inr (.inr ⟨holds.rip, spU⟩)))))⟩

theorem step_epilogue_nonret {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (hEpil : s.RIP ∈ [0x4009a6, 0x4009aa, 0x4009ab, 0x4009ad, 0x4009af, 0x4009b1, 0x4009b3])
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ stackChange ⟨s, .run i, u, es⟩ = .keep ∧
      0x4009a6 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x4009b4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hEpil
  rcases hEpil with pc | pc | pc | pc | pc | pc | pc
  · obtain ⟨holds, ext⟩ := row4009a6.step m active pc step
    have hrip : u.RIP = 0x4009aa := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩
  · obtain ⟨holds, ext⟩ := row4009aa.step m active pc step
    have hrip : u.RIP = 0x4009ab := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩
  · obtain ⟨holds, ext⟩ := row4009ab.step m active pc step
    have hrip : u.RIP = 0x4009ad := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩
  · obtain ⟨holds, ext⟩ := row4009ad.step m active pc step
    have hrip : u.RIP = 0x4009af := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩
  · obtain ⟨holds, ext⟩ := row4009af.step m active pc step
    have hrip : u.RIP = 0x4009b1 := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩
  · obtain ⟨holds, ext⟩ := row4009b1.step m active pc step
    have hrip : u.RIP = 0x4009b3 := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩
  · obtain ⟨holds, ext⟩ := row4009b3.step m active pc step
    have hrip : u.RIP = 0x4009b4 := holds.rip
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      stackChange_of_keepPC (by rw [pc]; decide +kernel), by rw [hrip]; decide, by rw [hrip]; decide⟩

private theorem body_row_step_cmov {h s i u es}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = 0x400c5e) (step : Engine.step P s (.run i) = .next u es) :
    MainBodyStepOut s u i es := by
  obtain ⟨holds, ext⟩ := row400c5e.step m active atPC step
  have selU : Control.selected u := selected_of_tables active (by unfold KernelTables; rw [ext])
  have hno : Component.reg 4 ∉ (row400c5e.effect (attemptState s i.bits)).components := by
    simp [row400c5e, GateEffectSite.ofModels, atFlags, cmovR64R64Effect, Effect.components, Write.component, Operand.component]; try decide
  have hsp : u.regValue .rsp = s.regValue .rsp := holds.agrees.agree (.reg 4) hno rfl
  have hrip : u.RIP = 0x400c62 := holds.rip
  exact ⟨selU, hsp, stackChange_of_keepPC (by rw [atPC]; decide +kernel),
    by rw [hrip]; decide, by rw [hrip]; decide⟩

def bodyP0PCs : List (BitVec 64) := [0x40098e, 0x400995, 0x40099b, 0x40099e, 0x4009b5, 0x4009be, 0x4009c7, 0x4009cc, 0x4009d1, 0x4009e0, 0x4009e3, 0x4009e6, 0x4009ee, 0x4009f4, 0x4009f9, 0x4009fe, 0x400a01, 0x400a06, 0x400a10, 0x400a15, 0x400a1f, 0x400a24, 0x400a2d, 0x400a32, 0x400a37, 0x400a40, 0x400a45, 0x400a48, 0x400a50, 0x400a56, 0x400a60, 0x400a69, 0x400a71, 0x400a7f, 0x400a8d, 0x400a93, 0x400a9f, 0x400aa2, 0x400aac, 0x400ab4, 0x400abc, 0x400ac4, 0x400ace, 0x400ad8, 0x400adb, 0x400ae2, 0x400ae9, 0x400af4, 0x400aff, 0x400b0a, 0x400b15, 0x400b20, 0x400b2a, 0x400b35, 0x400b40, 0x400b4b, 0x400b56, 0x400b5d, 0x400b66, 0x400b69, 0x400b6f, 0x400b70, 0x400b73, 0x400b76, 0x400b7e, 0x400b84, 0x400b8d, 0x400b96, 0x400b99, 0x400b9e, 0x400ba3, 0x400ba6, 0x400bab, 0x400bad, 0x400bb9, 0x400bbd, 0x400bc1, 0x400bc4, 0x400bc7, 0x400bcd, 0x400bd2, 0x400bde, 0x400bf1, 0x400bf9, 0x400c09, 0x400c1b, 0x400c2e, 0x400c41, 0x400c4a, 0x400c54]

theorem bodyP0_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (hMem : s.RIP ∈ bodyP0PCs) (step : Engine.step P s (.run i) = .next u es) :
    MainBodyStepOut s u i es := by
  simp only [bodyP0PCs, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact body_row_step row40098e 0x400990 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400995 0x400999 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40099b 0x40099e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40099e 0x4009a4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009b5 0x4009be m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009be 0x4009c7 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009c7 0x4009cc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009cc 0x4009d1 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009d1 0x4009e0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009e0 0x4009e3 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009e3 0x4009e6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009e6 0x4009e9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009ee 0x4009f2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009f4 0x4009f7 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009f9 0x4009fc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4009fe 0x400a01 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a01 0x400a04 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a06 0x400a10 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a10 0x400a15 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a15 0x400a1f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a1f 0x400a24 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a24 0x400a27 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a2d 0x400a32 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a32 0x400a37 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a37 0x400a40 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a40 0x400a45 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a45 0x400a48 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a48 0x400a4b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a50 0x400a54 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a56 0x400a5a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a60 0x400a63 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a69 0x400a6c m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a71 0x400a74 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a7f 0x400a82 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a8d 0x400a91 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a93 0x400a99 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400a9f 0x400aa2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400aa2 0x400aa7 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400aac 0x400aae m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ab4 0x400ab7 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400abc 0x400abe m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ac4 0x400ac9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ace 0x400ad2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ad8 0x400adb m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400adb 0x400ae2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ae2 0x400ae9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ae9 0x400af4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400af4 0x400aff m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400aff 0x400b0a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b0a 0x400b15 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b15 0x400b20 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b20 0x400b2a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b2a 0x400b35 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b35 0x400b40 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b40 0x400b4b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b4b 0x400b56 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b56 0x400b5d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b5d 0x400b66 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b66 0x400b69 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b69 0x400b6f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b6f 0x400b70 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b70 0x400b73 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b73 0x400b76 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b76 0x400b79 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b7e 0x400b82 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b84 0x400b87 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b8d 0x400b90 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b96 0x400b99 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b99 0x400b9c m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400b9e 0x400ba3 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ba3 0x400ba6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ba6 0x400bab m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bab 0x400bad m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bad 0x400bb3 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bb9 0x400bbd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bbd 0x400bc1 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bc1 0x400bc4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bc4 0x400bc7 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bc7 0x400bcd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bcd 0x400bd2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bd2 0x400bd5 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bde 0x400be6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bf1 0x400bf9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400bf9 0x400bfc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c09 0x400c10 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c1b 0x400c23 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c2e 0x400c36 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c41 0x400c48 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c4a 0x400c54 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c54 0x400c59 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)

def bodyP1PCs : List (BitVec 64) := [0x400c59, 0x400c5e, 0x400c62, 0x400c6c, 0x400c7b, 0x400c8a, 0x400c99, 0x400ca5, 0x400caf, 0x400cbd, 0x400cca, 0x400cd1, 0x400cd8, 0x400cdf, 0x400ce2, 0x400ce5, 0x400ce8, 0x400cf0, 0x400cf6, 0x400cff, 0x400d08, 0x400d0b, 0x400d10, 0x400d17, 0x400d28, 0x400d32, 0x400d39, 0x400d40, 0x400d45, 0x400d4d, 0x400d56, 0x400d60, 0x400d62, 0x400d64, 0x400d6a, 0x400d6e, 0x400d7a, 0x400d81, 0x400d88, 0x400d90, 0x400d9e, 0x400da8, 0x400daf, 0x400db6, 0x400dbb, 0x400dc3, 0x400dca, 0x400dcd, 0x400dd4, 0x400dda, 0x400ddd, 0x400de0, 0x400de5, 0x400deb, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d, 0x400e11, 0x400e15, 0x400e1a, 0x400e23, 0x400e30, 0x400e37, 0x400e3e, 0x400e43, 0x400e4a, 0x400e53, 0x400e5a, 0x400e5f, 0x400e6b, 0x400e7a, 0x400e7d, 0x400e80, 0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400ea2, 0x400eab, 0x400eb5, 0x400ebc, 0x400ec3, 0x400ec8, 0x400ecf, 0x400ed8, 0x400edf, 0x400ee2, 0x400ee9, 0x400eef, 0x400ef2, 0x400ef5, 0x400efa, 0x400f00]

theorem bodyP1_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (hMem : s.RIP ∈ bodyP1PCs) (step : Engine.step P s (.run i) = .next u es) :
    MainBodyStepOut s u i es := by
  simp only [bodyP1PCs, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact body_row_step row400c59 0x400c5e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step_cmov m active pc step
  · exact body_row_step row400c62 0x400c65 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c6c 0x400c74 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c7b 0x400c83 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c8a 0x400c92 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400c99 0x400c9e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ca5 0x400cad m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400caf 0x400cb7 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cbd 0x400cc4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cca 0x400ccf m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cd1 0x400cd8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cd8 0x400cdf m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cdf 0x400ce2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ce2 0x400ce5 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ce5 0x400ce8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ce8 0x400ceb m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cf0 0x400cf4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cf6 0x400cf9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400cff 0x400d02 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d08 0x400d0b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d0b 0x400d0e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d10 0x400d17 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d17 0x400d1b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d28 0x400d2c m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d32 0x400d39 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d39 0x400d40 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d40 0x400d45 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d45 0x400d48 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d4d 0x400d50 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d56 0x400d60 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d60 0x400d62 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d62 0x400d64 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d64 0x400d6a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d6a 0x400d6e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d6e 0x400d74 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d7a 0x400d81 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d81 0x400d88 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d88 0x400d8b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d90 0x400d93 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400d9e 0x400da2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400da8 0x400daf m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400daf 0x400db6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400db6 0x400dbb m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dbb 0x400dbe m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dc3 0x400dc8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dca 0x400dcd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dcd 0x400dd4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dd4 0x400dd8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dda 0x400ddd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ddd 0x400de0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400de0 0x400de3 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400de5 0x400de9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400deb 0x400df2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400df2 0x400df5 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400df5 0x400df9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400df9 0x400dfd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400dfd 0x400e01 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e01 0x400e05 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e05 0x400e09 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e09 0x400e0d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e0d 0x400e11 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e11 0x400e15 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e15 0x400e18 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e1a 0x400e1d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e23 0x400e2a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e30 0x400e37 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e37 0x400e3e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e3e 0x400e43 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e43 0x400e45 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e4a 0x400e4d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e53 0x400e5a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e5a 0x400e5f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e5f 0x400e66 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e6b 0x400e6f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e7a 0x400e7d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e7d 0x400e80 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e80 0x400e83 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e89 0x400e90 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e90 0x400e97 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e97 0x400e9a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400e9a 0x400e9d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ea2 0x400ea5 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400eab 0x400eaf m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400eb5 0x400ebc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ebc 0x400ec3 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ec3 0x400ec8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ec8 0x400eca m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ecf 0x400ed2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ed8 0x400edd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400edf 0x400ee2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ee2 0x400ee9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ee9 0x400eed m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400eef 0x400ef2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ef2 0x400ef5 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ef5 0x400ef8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400efa 0x400efe m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f00 0x400f07 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)

end ProvableZdr.Gate.Proof.Receive.MainRows
