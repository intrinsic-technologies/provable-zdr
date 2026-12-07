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

def throughWaitPCs : List (BitVec 64) :=
  [0x403837, 0x40383f, 0x403844, 0x403847, 0x403849, 0x40384e, 0x403852, 0x403854, 0x403857,
   0x40385d, 0x403860, 0x403865, 0x403868, 0x40386a, 0x40386e, 0x403874, 0x40387f, 0x40388a,
   0x403892, 0x403895]

theorem throughWaitCertificate {pc} (site : pc ∈ throughWaitPCs) : ParentCertificateAt pc := by
  simp only [throughWaitPCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s i caller selected ready gate image pc
    have checked := fun ib encoding {pre effect} cert =>
      parent_row (measured_parent_step (i := i) (pre := pre) (effect := effect) selected ready image pc ib encoding cert)
  · apply checked [0x48, 0x8d, 0xac, 0x24, 0x60, 0x01, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (lea_r64_effect_step 0x403837 0x48 (by kernel_decide) 5 (.sib 4 none 0 (.d32 0x160)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xbf, 0x01, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40383f 0xbf (by kernel_decide) 0x1) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x48, 0x89, 0xee] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x403844 0x48 0xee (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x31, 0xd2] (by kernel_decide)
      (StepEffectAt.of_model (xor_r32_r32_effect_step 0x403847 0xd2 (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xe8, 0xe2, 0xca, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data 0x403849 0xffffcae2 (by rw [hl]; decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [callEffect, pushEffect_components]
        exact WritableComponents.push (s := attemptState s i.bits) (p := 0x403849) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 186, 1494,
      Img.Fn.f_4011a0.b186 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.2.2.2.2.2.1 pc).1
  · apply checked [0x48, 0x83, 0xf8, 0xfc] (by kernel_decide)
      (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x40384e 0x48 0xf8 0xfc (by kernel_decide) (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x74, 0xeb] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel8_effect_step 0x403852 4 0xeb)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x48, 0x85, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x403854 0x48 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x0f, 0x88, 0x76, 0x1f, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x403857 8 0x1f76)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x4c, 0x89, 0xef] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40385d 0x4c 0xef (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xe8, 0x1b, 0xca, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data 0x403860 0xffffca1b (by rw [hl]; decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [callEffect, pushEffect_components]
        exact WritableComponents.push (s := attemptState s i.bits) (p := 0x403860) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 189, 1500,
      Img.Fn.f_4011a0.b189 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.2.1 pc).1
  · apply checked [0x48, 0x85, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x403865 0x48 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x74, 0x0a] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel8_effect_step 0x403868 4 0xa)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x48, 0x83, 0xf8, 0xfd] (by kernel_decide)
      (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x40386a 0x48 0xf8 0xfd (by kernel_decide) (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x0f, 0x85, 0x5f, 0x1f, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x40386e 5 0x1f5f)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x48, 0xc7, 0x83, 0x58, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x403874 0x48 (by kernel_decide) (.base 3 (.d32 0x3058)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM64Imm32Effect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x403874) (len := 8) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 192, 1505,
      Img.Fn.f_4011a0.b192 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.1 pc).1
  · apply checked [0xc7, 0x84, 0x24, 0xe0, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x40387f (.sib 4 none 0 (.d32 0x1e0)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM32Imm32Effect, storeEffect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x40387f) (len := 4) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 192, 1506,
      Img.Fn.f_4011a0.b192 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.1 pc).1
  · apply checked [0x48, 0x8d, 0xb4, 0x24, 0xe0, 0x01, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_model (lea_r64_effect_step 0x40388a 0x48 (by kernel_decide) 6 (.sib 4 none 0 (.d32 0x1e0)) (by kernel_decide) (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x4c, 0x89, 0xef] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x403892 0x4c 0xef (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0xe8, 0xc6, 0xc9, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data 0x403895 0xffffc9c6 (by rw [hl]; decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [callEffect, pushEffect_components]
        exact WritableComponents.push (s := attemptState s i.bits) (p := 0x403895) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 192, 1509,
      Img.Fn.f_4011a0.b192 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.2.2.2.2.2.1 pc).1

end ProvableZdr.Gate.Contracts.Sink
