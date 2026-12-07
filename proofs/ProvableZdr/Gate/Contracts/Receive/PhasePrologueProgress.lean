import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

local macro "phase_adjust " pc:num "," bytes:term "," idx:num "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_4011a0.fn,Img.place_f_4011a0⟩,0,$idx,Img.Fn.f_4011a0.b0 Img.place_f_4011a0⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bytes) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

private noncomputable def site_4011a0 : GateEffectSite :=
  phase_adjust 0x4011a0, [0x55], 0, 1,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a0 0x55 (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a0 0x55 (by decide)) t pf)

private noncomputable def site_4011a1 : GateEffectSite :=
  phase_adjust 0x4011a1, [0x41,0x57], 1, 3,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a1 0x41 0x57 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a1 0x41 0x57 (by decide) (by decide)) t pf)

private noncomputable def site_4011a3 : GateEffectSite :=
  phase_adjust 0x4011a3, [0x41,0x56], 2, 5,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a3 0x41 0x56 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a3 0x41 0x56 (by decide) (by decide)) t pf)

private noncomputable def site_4011a5 : GateEffectSite :=
  phase_adjust 0x4011a5, [0x41,0x55], 3, 7,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a5 0x41 0x55 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a5 0x41 0x55 (by decide) (by decide)) t pf)

private noncomputable def site_4011a7 : GateEffectSite :=
  phase_adjust 0x4011a7, [0x41,0x54], 4, 9,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_rex_effect_step_data 0x4011a7 0x41 0x54 (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_rex_effect_exact_data 0x4011a7 0x41 0x54 (by decide) (by decide)) t pf)

private noncomputable def site_4011a9 : GateEffectSite :=
  phase_adjust 0x4011a9, [0x53], 5, 11,
    (fun t pf => StepEffectAt.of_models (fun _ => push_r64_effect_step_data 0x4011a9 0x53 (by decide)) t pf),
    (fun t pf => StepExactAt.of_models (fun _ => push_r64_effect_exact_data 0x4011a9 0x53 (by decide)) t pf)

private noncomputable def site_4011aa : GateEffectSite :=
  phase_adjust 0x4011aa, [0x48,0x81,0xec,0xf8,0x05,0x00,0x00], 6, 13,
    (fun t pf => StepEffectAt.of_model (sub_r64_imm32_effect_step 0x4011aa 0x48 0xec 0x5f8 (by decide) (by decide) (by decide)) t pf),
    (fun t pf => StepExactAt.of_model (sub_r64_imm32_effect_exact 0x4011aa 0x48 0xec 0x5f8 (by decide) (by decide) (by decide)) t pf)

private noncomputable def prologueRows : List GateEffectSite :=
  [site_4011a0,site_4011a1,site_4011a3,site_4011a5,site_4011a7,site_4011a9,site_4011aa]

private theorem prologue_row_pcs : prologueRows.map GateEffectSite.pc =
    [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa] := by decide +kernel

private theorem prologue_regs : ∀ row ∈ prologueRows, ∀ (t : KernelState),
    Component.reg 7 ∉ (row.effect t).components := by
  intro row mem t
  simp only [prologueRows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (simp [site_4011a0, site_4011a1, site_4011a3, site_4011a5, site_4011a7, site_4011a9,
        GateEffectSite.ofModels, pushR64Effect]; done)
    | (simp only [site_4011aa, GateEffectSite.ofModels, subR64Imm32Effect, Effect.components,
        List.map, Write.component_reg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
       decide)

/-- Each prologue instruction keeps RDI and the kernel tables. -/
theorem gate_phase_prologue_registers {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (site : s.RIP ∈ [0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa]) :
    KernelTables s u ∧ u.regValue .rdi = s.regValue .rdi := by
  rw [←prologue_row_pcs] at site
  obtain ⟨row,member,eq⟩ := List.mem_map.mp site
  have result := row.step m active eq.symm run
  exact ⟨by unfold KernelTables; rw [result.2],
    result.1.agrees.agree (.reg 7) (prologue_regs row member _) rfl⟩

/-- gate_phase's prologue, ending at MOV RBX,RDI. -/
def phaseProloguePath : InstructionPath :=
  ⟨fun j => ([0x4011a0,0x4011a1,0x4011a3,0x4011a5,0x4011a7,0x4011a9,0x4011aa,0x4011b1] : List (BitVec 64)).getD j 0, 7⟩

theorem phase_prologue_incoming (coverage : GateTransferCoverage) : NoExceptionalIncoming phaseProloguePath :=
  NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) coverage

end ProvableZdr.Gate.Proof.Receive
