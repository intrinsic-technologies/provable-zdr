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

def beforeSleepPCs : List (BitVec 64) :=
  [0x4037aa, 0x4037ad, 0x4037b3, 0x4037b9, 0x4037bc, 0x4037c3, 0x4037ca, 0x4037d4, 0x4037d7,
   0x4037d9, 0x4037de, 0x4037e1, 0x4037e7, 0x4037ee, 0x4037f8, 0x4037fb, 0x4037fd, 0x403802,
   0x403805, 0x40380b, 0x403812, 0x40381c, 0x40381f, 0x403821, 0x403826, 0x403829, 0x40382f]

theorem beforeSleepCertificate {pc} (site : pc ∈ beforeSleepPCs) : ParentCertificateAt pc := by
  simp only [beforeSleepPCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro s i caller selected ready gate image pc
    have checked := fun ib encoding {pre effect} cert =>
      parent_row (measured_parent_step (i := i) (pre := pre) (effect := effect) selected ready image pc ib encoding cert)
  · apply checked [0x48, 0x85, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x4037aa 0x48 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x0f, 0x88, 0xae, 0x02, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x4037ad 8 0x2ae)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x0f, 0x84, 0x8b, 0x0c, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x4037b3 4 0xc8b)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x49, 0x89, 0xc5] (by kernel_decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4037b9 0x49 0xc5 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x48, 0x89, 0x83, 0x58, 0x30, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x4037bc 0x48 (by kernel_decide) 0 (.base 3 (.d32 0x3058)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM64R64Effect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x4037bc) (len := 8) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 176, 1467,
      Img.Fn.f_4011a0.b176 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0x48, 0x63, 0xbb, 0x40, 0x30, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x4037c3 0x48 (by kernel_decide) 7 (.base 3 (.d32 0x3040)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 176, 1468,
      Img.Fn.f_4011a0.b176 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.2.2.1 pc).1
  · apply checked [0xc7, 0x83, 0x40, 0x30, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x4037ca (.base 3 (.d32 0x3040)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM32Imm32Effect, storeEffect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x4037ca) (len := 4) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 176, 1469,
      Img.Fn.f_4011a0.b176 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.2.2.2.1 pc).1
  · apply checked [0x48, 0x85, 0xff] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x4037d4 0x48 0xff (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x78, 0x0e] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel8_effect_step 0x4037d7 8 0xe)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0xe8, 0x42, 0xca, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data 0x4037d9 0xffffca42 (by rw [hl]; decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [callEffect, pushEffect_components]
        exact WritableComponents.push (s := attemptState s i.bits) (p := 0x4037d9) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 177, 1472,
      Img.Fn.f_4011a0.b177 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.1 pc).1
  · apply checked [0x48, 0x85, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x4037de 0x48 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x0f, 0x88, 0xec, 0x1f, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x4037e1 8 0x1fec)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x48, 0x63, 0xbb, 0x4c, 0x30, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x4037e7 0x48 (by kernel_decide) 7 (.base 3 (.d32 0x304c)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 179, 1475,
      Img.Fn.f_4011a0.b179 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.1 pc).1
  · apply checked [0xc7, 0x83, 0x4c, 0x30, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x4037ee (.base 3 (.d32 0x304c)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM32Imm32Effect, storeEffect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x4037ee) (len := 4) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 179, 1476,
      Img.Fn.f_4011a0.b179 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0x48, 0x85, 0xff] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x4037f8 0x48 0xff (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x78, 0x0e] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel8_effect_step 0x4037fb 8 0xe)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0xe8, 0x1e, 0xca, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data 0x4037fd 0xffffca1e (by rw [hl]; decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [callEffect, pushEffect_components]
        exact WritableComponents.push (s := attemptState s i.bits) (p := 0x4037fd) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 180, 1479,
      Img.Fn.f_4011a0.b180 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.1 pc).1
  · apply checked [0x48, 0x85, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x403802 0x48 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x0f, 0x88, 0xc8, 0x1f, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x403805 8 0x1fc8)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x48, 0x63, 0xbb, 0x54, 0x30, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x40380b 0x48 (by kernel_decide) 7 (.base 3 (.d32 0x3054)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 182, 1482,
      Img.Fn.f_4011a0.b182 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.1 pc).1
  · apply checked [0xc7, 0x83, 0x54, 0x30, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x403812 (.base 3 (.d32 0x3054)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM32Imm32Effect, storeEffect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x403812) (len := 4) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 182, 1483,
      Img.Fn.f_4011a0.b182 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.2.1 pc).1
  · apply checked [0x48, 0x85, 0xff] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x40381c 0x48 0xff (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x78, 0x0e] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel8_effect_step 0x40381f 8 0xe)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0xe8, 0xfa, 0xc9, 0xff, 0xff] (by kernel_decide)
      (StepEffectAt.of_models (fun hl => (call_rel32_effect_step_data 0x403821 0xffffc9fa (by rw [hl]; decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [callEffect, pushEffect_components]
        exact WritableComponents.push (s := attemptState s i.bits) (p := 0x403821) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 183, 1486,
      Img.Fn.f_4011a0.b183 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.2.1 pc).1
  · apply checked [0x48, 0x85, 0xc0] (by kernel_decide)
      (StepEffectAt.of_model (test_r64_r64_effect_step 0x403826 0x48 0xc0 (by kernel_decide) (by kernel_decide)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    exact pc
  · apply checked [0x0f, 0x88, 0xa4, 0x1f, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (jcc_rel32_effect_step 0x403829 8 0x1fa4)) i.tsc i.pageFaultPresent) (fun _ => WritableComponents.noMemory rfl)
    intro tsc pf
    exact ⟨pc, fun _ => by rw [memoryLimit_memoryModel]; decide⟩
  · apply checked [0x48, 0x89, 0xac, 0x24, 0xd0, 0x01, 0x00, 0x00] (by kernel_decide)
      (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x40382f 0x48 (by kernel_decide) 5 (.sib 4 none 0 (.d32 0x1d0)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) i.tsc i.pageFaultPresent)
      (fun guard => by
        rw [movM64R64Effect_components]
        exact WritableComponents.store (s := attemptState s i.bits) (p := 0x40382f) (len := 8) guard)
    let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 185, 1489,
      Img.Fn.f_4011a0.b185 Img.place_f_4011a0⟩
    have h := gate.pre (loc := loc) (by rw [pc]; kernel_rfl) i
    exact (h.1 pc).1

end ProvableZdr.Gate.Contracts.Sink
