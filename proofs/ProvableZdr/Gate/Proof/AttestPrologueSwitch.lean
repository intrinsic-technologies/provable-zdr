import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.CallSetup.DispatcherSource
import ProvableZdr.Gate.Contracts.CallSetup.DirectCallArrival
import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import X86Proofs.Instructions.Push.Triple
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple

/-! # Self-contained ATTEST prologue & `gate_phase` switch stepper

Steps the 19-instruction prologue from `0x400d39` (right after the `0x400d32`
ATTEST marker) through `record_phase` (`0x400014..0x400020`) and `gate_phase`
(`0x4011a0..0x4011c0`) directly into the ATTEST branch `0x4013fd`.

Avoids importing the larger `AttestPhaseOp`/`AttestDrawRoute` hierarchy so
`AttestRegion` and `AttestCensus` have a minimal, fast import closure. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge X86 X86Proofs X86.UserProcess X86.Helpers X86Proofs.Lift CallSetup

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

local macro "attest_main_pro " pc:num "," bytes:term "," idx:num "," depth:num "," step:term "," precise:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 74, $idx, Img.Fn.f_400980.b74 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_model $step t p) (fun t p => StepExactAt.of_model $precise t p)
    (by kernel_rfl)
    (by apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
          ($pc - 0x400000) (List.length $bytes) <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)
    (by intro s g; exact lifted_pre g, $depth) (by intro s; rfl))

private noncomputable def proMainRow : Fin 4 → GateEffectSite
  | 0 => attest_main_pro 0x400d32, [0x48,0xc7,0xc7,0x40,0xe0,0x44,0x00], 197, 1,
      (mov_r64_imm32_effect_step 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040),
      (mov_r64_imm32_effect_exact 0x400d32 0x48 0xc7 (by decide) (by decide) (by decide) 0x44e040)
  | 1 => attest_main_pro 0x400d39, [0x48,0xc7,0xc6,0x08,0xe0,0x44,0x00], 198, 3,
      (mov_r64_imm32_effect_step 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008),
      (mov_r64_imm32_effect_exact 0x400d39 0x48 0xc6 (by decide) (by decide) (by decide) 0x44e008)
  | 2 => attest_main_pro 0x400d40, [0xba,0x01,0x00,0x00,0x00], 199, 5,
      (mov_r32_imm32_effect_step 0x400d40 0xba (by decide) 1),
      (mov_r32_imm32_effect_exact 0x400d40 0xba (by decide) 1)
  | 3 => attest_main_pro 0x400d45, [0x4c,0x89,0xf1], 200, 7,
      (mov_r64_r64_effect_step 0x400d45 0x4c 0xf1 (by decide) (by decide)),
      (mov_r64_r64_effect_exact 0x400d45 0x4c 0xf1 (by decide) (by decide))

local macro "record_pro_site " pc:num "," bytes:term "," idx:num "," depth:num "," step:term "," model:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩, 0, $idx, Img.Fn.f_400014.b0 Img.place_f_400014⟩
      $step $model (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bytes) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g, $depth) (by intro s; rfl))

private noncomputable def proSaveR12 : GateEffectSite :=
  record_pro_site 0x400014, [0x41,0x54], 0, 1,
    (fun t p => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x400014 0x41 0x54 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x400014 0x41 0x54 (by decide) (by decide)) t p)

private noncomputable def proCopyRsp : GateEffectSite :=
  record_pro_site 0x400016, [0x49,0x89,0xe4], 1, 3,
    (fun t p => StepEffectAt.of_model (mov_r64_r64_effect_step 0x400016 0x49 0xe4 (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (mov_r64_r64_effect_exact 0x400016 0x49 0xe4 (by decide) (by decide)) t p)

private noncomputable def proGateTop : GateEffectSite :=
  record_pro_site 0x400019, [0x48,0x8d,0x25,0xe0,0x7f,0x04,0], 2, 5,
    (fun t p => StepEffectAt.of_model (lea_r64_effect_step 0x400019 0x48 (by decide) 4 (.rip 0x47fe0) (by decide) (by decide) (by decide)) t p),
    (fun t p => StepExactAt.of_model (lea_r64_effect_exact 0x400019 0x48 (by decide) 4 (.rip 0x47fe0) (by decide) (by decide) (by decide)) t p)

local macro "phase_pro_site " pc:num "," bytes:term "," idx:num "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 0, $idx, Img.Fn.f_4011a0.b0 Img.place_f_4011a0⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bytes) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g, $depth) (by intro s; rfl))

private noncomputable def proSite_4011a0 : GateEffectSite :=
  phase_pro_site 0x4011a0, [0x55], 0, 1,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a0 0x55 (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a0 0x55 (by decide)) t pf)

private noncomputable def proSite_4011a1 : GateEffectSite :=
  phase_pro_site 0x4011a1, [0x41,0x57], 1, 3,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a1 0x41 0x57 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a1 0x41 0x57 (by decide) (by decide)) t pf)

private noncomputable def proSite_4011a3 : GateEffectSite :=
  phase_pro_site 0x4011a3, [0x41,0x56], 2, 5,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a3 0x41 0x56 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a3 0x41 0x56 (by decide) (by decide)) t pf)

private noncomputable def proSite_4011a5 : GateEffectSite :=
  phase_pro_site 0x4011a5, [0x41,0x55], 3, 7,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a5 0x41 0x55 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a5 0x41 0x55 (by decide) (by decide)) t pf)

private noncomputable def proSite_4011a7 : GateEffectSite :=
  phase_pro_site 0x4011a7, [0x41,0x54], 4, 9,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a7 0x41 0x54 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a7 0x41 0x54 (by decide) (by decide)) t pf)

private noncomputable def proSite_4011a9 : GateEffectSite :=
  phase_pro_site 0x4011a9, [0x53], 5, 11,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a9 0x53 (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a9 0x53 (by decide)) t pf)

private noncomputable def proSite_4011aa : GateEffectSite :=
  phase_pro_site 0x4011aa, [0x48,0x81,0xec,0xf8,0x05,0x00,0x00], 6, 13,
    (fun t pf => StepEffectAt.of_model (sub_r64_imm32_effect_step 0x4011aa 0x48 0xec 0x5f8 (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_model (sub_r64_imm32_effect_exact 0x4011aa 0x48 0xec 0x5f8 (by decide) (by decide) (by decide)) t pf)

private noncomputable def proSite_4011b1 : GateEffectSite :=
  phase_effect 0x4011b1, [0x48,0x89,0xfb], 3, 0, 7, Img.Fn.f_4011a0.b0, 15,
    (fun t pf => StepEffectAt.of_model (mov_r64_r64_effect_step 0x4011b1 0x48 0xfb (by decide +kernel) (by decide +kernel)) t pf),
    (fun t pf => StepExactAt.of_model (mov_r64_r64_effect_exact 0x4011b1 0x48 0xfb (by decide +kernel) (by decide +kernel)) t pf)

private noncomputable def proSite_4011b4 : GateEffectSite :=
  phase_effect 0x4011b4, [0x8d,0x42,0xff], 3, 0, 8, Img.Fn.f_4011a0.b0, 17,
    (fun t pf => StepEffectAt.of_model (lea_r32_effect_step 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t pf),
    (fun t pf => StepExactAt.of_model (lea_r32_effect_exact 0x4011b4 0 (.base 2 (.d8 0xff)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t pf)

private noncomputable def proSite_4011b7 : GateEffectSite :=
  phase_effect 0x4011b7, [0x83,0xf8,0x05], 3, 0, 9, Img.Fn.f_4011a0.b0, 20,
    (fun t pf => StepEffectAt.of_model (cmp_r32_imm8_effect_step 0x4011b7 0xf8 0x5 (by decide +kernel) (by decide +kernel)) t pf),
    (fun t pf => StepExactAt.of_model (cmp_r32_imm8_effect_exact 0x4011b7 0xf8 0x5 (by decide +kernel) (by decide +kernel)) t pf)

def attestOpPC (j : Nat) : BitVec 64 :=
  ([0x400d32,0x400d39,0x400d40,0x400d45,0x400d48,0x400014,0x400016,0x400019,0x400020,
    0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa,0x4011b1] : List (BitVec 64)).getD j 0

/-- Prologue state from `0x400d39` through `0x4011b1` with `RDI = 0x44e040` and
(once past `0x400d40`) `EDX = 1`. -/
def AttestOpAt (s : KernelState) : Prop :=
  ∃ j : Fin 17, 1 ≤ j.val ∧ s.RIP = attestOpPC j ∧ s.regValue .rdi = 0x44e040 ∧
    (3 ≤ j.val → (s.regValue .rdx).setWidth 32 = 1)

/-- `gate_phase` switch state (`0x4011b4..0x4011c0`) when entered with `EDX = 1`. -/
def AttestSwitchAt (s : KernelState) : Prop :=
  (s.RIP = 0x4011b4 ∧ (s.regValue .rdx).setWidth 32 = 1) ∨
  (s.RIP = 0x4011b7 ∧ s.regValue .rax = 0) ∨
  (s.RIP = 0x4011ba ∧ s.regValue .rax = 0 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).CF = true) ∨
  (s.RIP = 0x4011c0 ∧ s.regValue .rax = 0)

private theorem pro_row {h a b i es} (row : GateEffectSite) (m : Control.MachineControl h a)
    (on : Control.selected a) (pc : a.RIP = row.pc) (step : Engine.step P a (.run i) = .next b es)
    (no7 : Component.reg 7 ∉ (row.effect (attemptState a i.bits)).components)
    (no2 : Component.reg 2 ∉ (row.effect (attemptState a i.bits)).components) :
    KernelTables a b ∧ b.RIP = (row.effect (attemptState a i.bits)).rip ∧
      b.regValue .rdi = a.regValue .rdi ∧ b.regValue .rdx = a.regValue .rdx := by
  obtain ⟨eff, ext⟩ := row.step m on pc step
  exact ⟨by unfold KernelTables; rw [ext], eff.rip, eff.agrees.agree (.reg 7) no7 rfl, eff.agrees.agree (.reg 2) no2 rfl⟩

private theorem pro_call {h a b i es dest} (m : Control.MachineControl h a)
    (on : Control.selected a) (step : Engine.step P a (.run i) = .next b es)
    (direct : gateCallLength a.RIP.toNat = some 5)
    (target : relativeBranchAt a.RIP.toNat = some dest) :
    KernelTables a b ∧ b.RIP = dest ∧ b.regValue .rdi = a.regValue .rdi ∧ b.regValue .rdx = a.regValue .rdx := by
  obtain ⟨row, _, atRow, _⟩ := gateCallSite_of_length direct
  obtain ⟨_, _, tables, _⟩ := row.push m on atRow step
  have current := tables.project KernelData.current (fun _ _ => rfl)
  have task := tables.project (fun k => k.task? pid1) (fun _ _ => rfl)
  have sel : Control.selected b := ⟨current.trans on.1, task ▸ on.2⟩
  have reached := (direct_call_target m on direct step (target := b.RIP)
    ⟨_, Control.activeContext sel.1 sel.2, rfl⟩).2.2
  exact ⟨tables, Option.some.inj (reached.symm.trans target), row.register m on atRow step 7 (by decide),
    row.register m on atRow step 2 (by decide)⟩

theorem attestOpPC_inj : ∀ {j k : Fin 17}, attestOpPC j = attestOpPC k → j = k := by
  decide

set_option maxHeartbeats 8000000 in
theorem attest_pro_op_step {h a b i es} (m : Control.MachineControl h a) (on : Control.selected a)
    (src : AttestOpAt a) (more : a.RIP ≠ 0x4011b1)
    (step : Engine.step P a (.run i) = .next b es) :
    KernelTables a b ∧ AttestOpAt b ∧
      ∀ k : Fin 17, a.RIP = attestOpPC k → b.RIP = attestOpPC (k.val + 1) := by
  obtain ⟨⟨n, hn⟩, pos, pc, di, dx⟩ := src
  change a.RIP = attestOpPC n at pc
  change 3 ≤ n → _ at dx
  have mkNext : ∀ (m' : Fin 17), b.RIP = attestOpPC (n + 1) →
      ∀ k : Fin 17, a.RIP = attestOpPC k → b.RIP = attestOpPC (k.val + 1) := by
    intro _ hrip k hk
    have hkeq : k = ⟨n, hn⟩ := attestOpPC_inj (hk.symm.trans pc)
    rw [hkeq]; exact hrip
  match n with
  | 1 =>
    obtain ⟨t, rip, di', _⟩ := pro_row (proMainRow 1) m on pc step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    exact ⟨t, ⟨⟨2, by decide⟩, by decide, rip, di'.trans di, fun h => absurd h (by decide)⟩, mkNext ⟨2, by decide⟩ rip⟩
  | 2 =>
    obtain ⟨eff, ext⟩ := (proMainRow 2).step m on pc step
    have rdx : b.regValue .rdx = (1 : BitVec 32).setWidth 64 := eff.writes
    exact ⟨by unfold KernelTables; rw [ext], ⟨⟨3, by decide⟩, by decide, eff.rip,
      (show b.regValue .rdi = a.regValue .rdi from eff.agrees.agree (.reg 7) (of_decide_eq_true rfl) rfl).trans di,
      fun _ => by rw [rdx]; decide⟩, mkNext ⟨3, by decide⟩ eff.rip⟩
  | 3 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row (proMainRow 3) m on pc step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    exact ⟨t, ⟨⟨4, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨4, by decide⟩ rip⟩
  | 4 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_call (dest := 0x400014) m on step (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
    exact ⟨t, ⟨⟨5, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨5, by decide⟩ rip⟩
  | 5 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSaveR12 m on pc step
      (by change Component.reg 7 ∉ (pushR64Effect 0x400014 2 12 (attemptState a i.bits)).components; rw [pushR64Effect_components]; simp <;> decide)
      (by change Component.reg 2 ∉ (pushR64Effect 0x400014 2 12 (attemptState a i.bits)).components; rw [pushR64Effect_components]; simp <;> decide)
    exact ⟨t, ⟨⟨6, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨6, by decide⟩ rip⟩
  | 6 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proCopyRsp m on pc step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    exact ⟨t, ⟨⟨7, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨7, by decide⟩ rip⟩
  | 7 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proGateTop m on pc step (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    exact ⟨t, ⟨⟨8, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨8, by decide⟩ rip⟩
  | 8 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_call (dest := 0x4011a0) m on step (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel)
    exact ⟨t, ⟨⟨9, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨9, by decide⟩ rip⟩
  | 9 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011a0 m on pc step
      (by simp [proSite_4011a0, GateEffectSite.ofModels, pushR64Effect])
      (by simp [proSite_4011a0, GateEffectSite.ofModels, pushR64Effect])
    exact ⟨t, ⟨⟨10, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨10, by decide⟩ rip⟩
  | 10 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011a1 m on pc step
      (by simp [proSite_4011a1, GateEffectSite.ofModels, pushR64Effect])
      (by simp [proSite_4011a1, GateEffectSite.ofModels, pushR64Effect])
    exact ⟨t, ⟨⟨11, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨11, by decide⟩ rip⟩
  | 11 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011a3 m on pc step
      (by simp [proSite_4011a3, GateEffectSite.ofModels, pushR64Effect])
      (by simp [proSite_4011a3, GateEffectSite.ofModels, pushR64Effect])
    exact ⟨t, ⟨⟨12, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨12, by decide⟩ rip⟩
  | 12 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011a5 m on pc step
      (by simp [proSite_4011a5, GateEffectSite.ofModels, pushR64Effect])
      (by simp [proSite_4011a5, GateEffectSite.ofModels, pushR64Effect])
    exact ⟨t, ⟨⟨13, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨13, by decide⟩ rip⟩
  | 13 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011a7 m on pc step
      (by simp [proSite_4011a7, GateEffectSite.ofModels, pushR64Effect])
      (by simp [proSite_4011a7, GateEffectSite.ofModels, pushR64Effect])
    exact ⟨t, ⟨⟨14, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨14, by decide⟩ rip⟩
  | 14 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011a9 m on pc step
      (by simp [proSite_4011a9, GateEffectSite.ofModels, pushR64Effect])
      (by simp [proSite_4011a9, GateEffectSite.ofModels, pushR64Effect])
    exact ⟨t, ⟨⟨15, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨15, by decide⟩ rip⟩
  | 15 =>
    obtain ⟨t, rip, di', dx'⟩ := pro_row proSite_4011aa m on pc step
      (by simp only [proSite_4011aa, GateEffectSite.ofModels, subR64Imm32Effect, Effect.components,
        List.map, Write.component_reg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; decide)
      (by simp only [proSite_4011aa, GateEffectSite.ofModels, subR64Imm32Effect, Effect.components,
        List.map, Write.component_reg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; decide)
    exact ⟨t, ⟨⟨16, by decide⟩, by decide, rip, di'.trans di, fun _ => by rw [dx']; exact dx (by decide)⟩, mkNext ⟨16, by decide⟩ rip⟩
  | 16 => exact (more pc).elim
  | 0 => exact absurd pos (by show ¬ 1 ≤ 0; decide)
  | k+17 => omega

theorem attest_pro_mov_step {h a b i es} (m : Control.MachineControl h a) (on : Control.selected a)
    (pc : a.RIP = 0x4011b1) (edx : (a.regValue .rdx).setWidth 32 = 1)
    (step : Engine.step P a (.run i) = .next b es) :
    KernelTables a b ∧ AttestSwitchAt b := by
  obtain ⟨eff, ext⟩ := proSite_4011b1.step m on pc step
  have rdx : b.regValue .rdx = a.regValue .rdx :=
    eff.agrees.agree (.reg 2) (of_decide_eq_true rfl) rfl
  exact ⟨by unfold KernelTables; rw [ext], .inl ⟨eff.rip, rdx ▸ edx⟩⟩

theorem attest_pro_switch_step {h a b i es w} (inv : Invariant installed h a w)
    (on : Control.selected a) (src : AttestSwitchAt a)
    (step : Engine.step P a (.run i) = .next b es) :
    KernelTables a b ∧ (AttestSwitchAt b ∨ b.RIP = 0x4013fd) := by
  have m := inv.endpoint.refined.machine
  rcases src with ⟨pc, edx⟩ | ⟨pc, rax⟩ | ⟨pc, rax, cf⟩ | ⟨pc, rax⟩
  · obtain ⟨eff, ext⟩ := proSite_4011b4.step m on pc step
    have hrax : b.regValue .rax = 0 := by
      have w0 := eff.writes
      change b.regValue .rax = (((a.regValue .rdx + (0xffffffffffffffff : BitVec 64)).setWidth 32).setWidth 64) at w0
      rw [w0, BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), edx]
      decide
    exact ⟨by unfold KernelTables; rw [ext], .inl (.inr (.inl ⟨eff.rip, hrax⟩))⟩
  · obtain ⟨eff, ext⟩ := proSite_4011b7.step m on pc step
    have hrax : b.regValue .rax = 0 :=
      (show b.regValue .rax = a.regValue .rax from eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl).trans rax
    have hcf : (StatusFlags.ofRFLAGS b.RFLAGS).CF = true := by
      have h1 := eff.flags.1
      change (StatusFlags.ofRFLAGS b.RFLAGS).CF = (cmpSpec ((a.regValue .rax).setWidth 32) 5).CF at h1
      rw [h1, rax]
      decide
    exact ⟨by unfold KernelTables; rw [ext], .inl (.inr (.inr (.inl ⟨eff.rip, hrax, hcf⟩)))⟩
  · obtain ⟨_, ext, gpr, dest⟩ := jumpForm_step_exact (.jcc32 7 0xed) m on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
    have hcc : condHolds 7 (StatusFlags.ofRFLAGS a.RFLAGS) = false := by
      rw [condHolds_7, cf]; rfl
    have hrip : b.RIP = 0x4011c0 := by rw [dest, hcc, pc]; decide
    have hrax : b.regValue .rax = 0 := by
      change b.GPR[gprIndex 0] = 0; rw [gpr]; exact rax
    exact ⟨by unfold KernelTables; rw [ext], .inl (.inr (.inr (.inr ⟨hrip, hrax⟩)))⟩
  · obtain ⟨tables, _⟩ := dispatcher_jump_frame m on pc step
    obtain ⟨target, _, _, _, _⟩ := dispatcher_jump_row inv on pc ⟨0, by decide⟩ rax step
    have h0 : Successor.phaseTarget ⟨0, by decide⟩ = 0x4013fd := by decide +kernel
    have hrip : b.RIP = 0x4013fd := BitVec.toNat_inj.mp (target.trans h0)
    exact ⟨tables, .inr hrip⟩

end ProvableZdr.Gate.Proof.Receive
