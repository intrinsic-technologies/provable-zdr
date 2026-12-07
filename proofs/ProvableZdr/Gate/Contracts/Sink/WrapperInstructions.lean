import ProvableZdr.Gate.Contracts.Sink.Ordinary
import X86Proofs.Instructions.Branch.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Lift.Literal

namespace ProvableZdr.Gate.Contracts.Sink
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof

def wrapperPCs : List (BitVec 64) :=
  [0x400216, 0x400220, 0x400222, 0x400224, 0x400227, 0x40022a, 0x40022d, 0x400234, 0x400260,
   0x400262, 0x400265, 0x400268, 0x40026b, 0x400272, 0x400280, 0x400285, 0x400287, 0x40028a,
   0x40028d, 0x400290, 0x400297, 0x400330, 0x400333, 0x400336, 0x400339, 0x40033e, 0x400341,
   0x400344, 0x40034b]

theorem wrapperCertificate {pc} (site : pc ∈ wrapperPCs) : ParentCertificateAt pc := by
  simp only [wrapperPCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s i caller selected ready gate image pc
    have checked := fun ib encoding {pre effect} cert =>
      parent_row (measured_parent_step (i := i) (pre := pre) (effect := effect) selected ready image pc ib encoding cert)
  · apply checked [0xc3] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (ret_effect_step_data 0x400216)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_400200.fn, Img.place_f_400200⟩, 2, 8,
      Img.Fn.f_400200.b2 Img.place_f_400200⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0x31, 0xf6] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400220 0xf6 (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400222 0xd2 (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400224 0x45 0xd2 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400227 0x45 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc9] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40022a 0x45 0xc9 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xb8, 0x03, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40022d 0xb8 (by kernel_decide) 0x3) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xc3] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (ret_effect_step_data 0x400234)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_400220.fn, Img.place_f_400220⟩, 2, 7,
      Img.Fn.f_400220.b2 Img.place_f_400220⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400260 0xd2 (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400262 0x45 0xd2 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400265 0x45 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc9] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400268 0x45 0xc9 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xb8, 0x3d, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40026b 0xb8 (by kernel_decide) 0x3d) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xc3] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (ret_effect_step_data 0x400272)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_400260.fn, Img.place_f_400260⟩, 2, 6,
      Img.Fn.f_400260.b2 Img.place_f_400260⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0xbe, 0x09, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400280 0xbe (by kernel_decide) 0x9) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400285 0xd2 (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400287 0x45 0xd2 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40028a 0x45 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc9] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40028d 0x45 0xc9 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xb8, 0x3e, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400290 0xb8 (by kernel_decide) 0x3e) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xc3] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (ret_effect_step_data 0x400297)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_400280.fn, Img.place_f_400280⟩, 2, 7,
      Img.Fn.f_400280.b2 Img.place_f_400280⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0x49, 0x89, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400330 0x49 0xd2 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x48, 0x89, 0xf2] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400333 0x48 0xf2 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x48, 0x89, 0xfe] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400336 0x48 0xfe (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xbf, 0x01, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400339 0xbf (by kernel_decide) 0x1) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x40033e 0x45 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x45, 0x31, 0xc9] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x400341 0x45 0xc9 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xb8, 0xe6, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400344 0xb8 (by kernel_decide) 0xe6) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xc3] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (ret_effect_step_data 0x40034b)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_400330.fn, Img.place_f_400330⟩, 2, 8,
      Img.Fn.f_400330.b2 Img.place_f_400330⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1

end ProvableZdr.Gate.Contracts.Sink
