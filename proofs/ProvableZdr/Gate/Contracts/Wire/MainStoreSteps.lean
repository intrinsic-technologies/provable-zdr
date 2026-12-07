import ProvableZdr.Gate.Contracts.Wire.MainStoreReads
import LinuxUserProofs.Lift.Engine
import X86Proofs.Lift.Generated.Footprints.MovStore

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Img Img.Fn.f_400980

def MainRipStore.bytes : MainRipStore → List UInt8
  | .at400adb => [0x4C, 0x89, 0x35, 0x26, 0xD5, 0x04, 0x00]
  | .at400ae2 => [0x48, 0x89, 0x15, 0x27, 0xD5, 0x04, 0x00]
  | .at400ae9 => [0x48, 0xC7, 0x05, 0x24, 0xD5, 0x04, 0x00, 0x05, 0x71, 0x40, 0x00]
  | .at400af4 => [0x48, 0xC7, 0x05, 0x21, 0xD5, 0x04, 0x00, 0xFE, 0xFF, 0x00, 0x00]
  | .at400aff => [0x48, 0xC7, 0x05, 0x1E, 0xD5, 0x04, 0x00, 0xFE, 0xFF, 0x00, 0x00]
  | .at400b0a => [0x48, 0xC7, 0x05, 0x1B, 0xD5, 0x04, 0x00, 0xF4, 0x9F, 0x07, 0x00]
  | .at400b15 => [0x48, 0xC7, 0x05, 0x18, 0xD5, 0x04, 0x00, 0xE8, 0xA1, 0x07, 0x00]
  | .at400b20 => [0xC7, 0x05, 0xB2, 0x05, 0x15, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]
  | .at400b2a => [0x48, 0xC7, 0x05, 0x4B, 0x05, 0x05, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]
  | .at400b35 => [0x48, 0xC7, 0x05, 0x48, 0x05, 0x05, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]
  | .at400b40 => [0x48, 0xC7, 0x05, 0x45, 0x05, 0x05, 0x00, 0xFF, 0xFF, 0xFF, 0xFF]
  | .at400b4b => [0x48, 0xC7, 0x05, 0x42, 0x05, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00]
  | .at400b56 => [0xC6, 0x05, 0xA4, 0xD4, 0x04, 0x00, 0x01]
  | .at400d56 => [0xC7, 0x05, 0x81, 0x03, 0x15, 0x00, 0x5A, 0x47, 0x31, 0x81]
  | .at400d64 => [0x89, 0x0D, 0x7B, 0x03, 0x15, 0x00]
  | .at400fa2 => [0x48, 0x89, 0x05, 0x27, 0x01, 0x15, 0x00]
  | .at400ff3 => [0x89, 0x05, 0xE3, 0x00, 0x15, 0x00]
  | .at400ff9 => [0xC6, 0x05, 0xE0, 0x00, 0x15, 0x00, 0x02]
  | .at401061 => [0x48, 0x89, 0x05, 0x79, 0x00, 0x15, 0x00]
  | .at401150 => [0x48, 0x89, 0x05, 0x8A, 0xFF, 0x14, 0x00]

noncomputable def MainRipStore.effect : MainRipStore → KernelState → X86Proofs.Effect
  | .at400adb => (movM64R64Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 85) 14 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 9)))
  | .at400ae2 => (movM64R64Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 86) 2 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 10)))
  | .at400ae9 => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 87) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 11)) 0x407105)
  | .at400af4 => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 88) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 12)) 0xfffe)
  | .at400aff => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 89) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 13)) 0xfffe)
  | .at400b0a => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 90) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 14)) 0x79ff4)
  | .at400b15 => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 91) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 15)) 0x7a1e8)
  | .at400b20 => (movM32Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 92) 10 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 16)) 0xffffffff)
  | .at400b2a => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 93) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 17)) 0xffffffff)
  | .at400b35 => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 94) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 18)) 0xffffffff)
  | .at400b40 => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 95) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 19)) 0xffffffff)
  | .at400b4b => (movM64Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 96) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 20)) 0x0)
  | .at400b56 => (movM8Imm8Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 97) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 21)) 0x1)
  | .at400d56 => (movM32Imm32Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 204) 10 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 29)) 0x8131475a)
  | .at400d64 => (movM32R32LowEffect (Img.place_f_400980.pc Img.Fn.f_400980.code 207) 1 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 30)))
  | .at400fa2 => (movM64R64Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 334) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 46)))
  | .at400ff3 => (movM32R32LowEffect (Img.place_f_400980.pc Img.Fn.f_400980.code 350) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 49)))
  | .at400ff9 => (movM8Imm8Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 351) (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 50)) 0x2)
  | .at401061 => (movM64R64Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 378) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 51)))
  | .at401150 => (movM64R64Effect (Img.place_f_400980.pc Img.Fn.f_400980.code 435) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 55)))

def MainRipStore.pre (row : MainRipStore) (s : KernelState) : Prop :=
  ForAllInputs (DataStorePre row.pc (fun _ => row.address) (row.width / 8)) s

theorem MainRipStore.pre_of_guards (row : MainRipStore) {t : KernelState}
    (guard : Control.guards row.pc t row.location.body) : row.pre t := by
  cases row with
  | at400adb => exact (guard.2.2.1 rfl).1
  | at400ae2 => exact (guard.2.2.2.1 rfl).1
  | at400ae9 => exact (guard.2.2.2.2.1 rfl).1
  | at400af4 => exact (guard.2.2.2.2.2.1 rfl).1
  | at400aff => exact (guard.2.2.2.2.2.2.1 rfl).1
  | at400b0a => exact (guard.2.2.2.2.2.2.2.1 rfl).1
  | at400b15 => exact (guard.2.2.2.2.2.2.2.2.1 rfl).1
  | at400b20 => exact (guard.2.2.2.2.2.2.2.2.2.1 rfl).1
  | at400b2a => exact (guard.2.2.2.2.2.2.2.2.2.2.1 rfl).1
  | at400b35 => exact (guard.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
  | at400b40 => exact (guard.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
  | at400b4b => exact (guard.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
  | at400b56 => exact (guard.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
  | at400d56 => exact (guard.1 rfl).1
  | at400d64 => exact (guard.2.2.2.2.2.1 rfl).1
  | at400fa2 => exact (guard.2.2.1 rfl).1
  | at400ff3 => exact (guard.1 rfl).1
  | at400ff9 => exact (guard.2.1 rfl).1
  | at401061 => exact (guard.2.2.1 rfl).1
  | at401150 => exact (guard.2.2.1 rfl).1

theorem MainRipStore.encoding (row : MainRipStore) (tsc : BitVec 64) (pf : Bool) :
    StepEffectAt tsc pf row.pre (codeRange row.pc row.bytes) row.effect ∧
    StepExactAt tsc pf row.pre (codeRange row.pc row.bytes) row.effect := by
  cases row with
  | at400adb => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_f_400980.pc code 85) 0x4c (by kernel_decide) 6 (.rip (place_f_400980.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_f_400980.pc code 85) 0x4c (by kernel_decide) 6 (.rip (place_f_400980.rel32 code 9)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩
  | at400ae2 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_f_400980.pc code 86) 0x48 (by kernel_decide) 2 (.rip (place_f_400980.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_f_400980.pc code 86) 0x48 (by kernel_decide) 2 (.rip (place_f_400980.rel32 code 10)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩
  | at400ae9 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 87) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x407105)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 87) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 11)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x407105)) tsc pf⟩
  | at400af4 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 88) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffe)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 88) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 12)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffe)) tsc pf⟩
  | at400aff => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 89) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffe)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 89) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 13)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xfffe)) tsc pf⟩
  | at400b0a => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 90) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 14)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x79ff4)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 90) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 14)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x79ff4)) tsc pf⟩
  | at400b15 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 91) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 15)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x7a1e8)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 91) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 15)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x7a1e8)) tsc pf⟩
  | at400b20 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_f_400980.pc code 92) (.rip (place_f_400980.rel32 code 16)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_f_400980.pc code 92) (.rip (place_f_400980.rel32 code 16)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf⟩
  | at400b2a => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 93) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 93) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 17)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf⟩
  | at400b35 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 94) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 94) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 18)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf⟩
  | at400b40 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 95) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 95) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 19)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0xffffffff)) tsc pf⟩
  | at400b4b => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data (place_f_400980.pc code 96) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data (place_f_400980.pc code 96) 0x48 (by kernel_decide) (.rip (place_f_400980.rel32 code 20)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x0)) tsc pf⟩
  | at400b56 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place_f_400980.pc code 97) (.rip (place_f_400980.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place_f_400980.pc code 97) (.rip (place_f_400980.rel32 code 21)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x1)) tsc pf⟩
  | at400d56 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data (place_f_400980.pc code 204) (.rip (place_f_400980.rel32 code 29)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x8131475a)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data (place_f_400980.pc code 204) (.rip (place_f_400980.rel32 code 29)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x8131475a)) tsc pf⟩
  | at400d64 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_f_400980.pc code 207) 1 (.rip (place_f_400980.rel32 code 30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_f_400980.pc code 207) 1 (.rip (place_f_400980.rel32 code 30)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩
  | at400fa2 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_f_400980.pc code 334) 0x48 (by kernel_decide) 0 (.rip (place_f_400980.rel32 code 46)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_f_400980.pc code 334) 0x48 (by kernel_decide) 0 (.rip (place_f_400980.rel32 code 46)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩
  | at400ff3 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data (place_f_400980.pc code 350) 0 (.rip (place_f_400980.rel32 code 49)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data (place_f_400980.pc code 350) 0 (.rip (place_f_400980.rel32 code 49)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩
  | at400ff9 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data (place_f_400980.pc code 351) (.rip (place_f_400980.rel32 code 50)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2)) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data (place_f_400980.pc code 351) (.rip (place_f_400980.rel32 code 50)) (by kernel_decide) (by kernel_decide) (by kernel_decide) 0x2)) tsc pf⟩
  | at401061 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_f_400980.pc code 378) 0x48 (by kernel_decide) 0 (.rip (place_f_400980.rel32 code 51)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_f_400980.pc code 378) 0x48 (by kernel_decide) 0 (.rip (place_f_400980.rel32 code 51)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩
  | at401150 => exact ⟨StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data (place_f_400980.pc code 435) 0x48 (by kernel_decide) 0 (.rip (place_f_400980.rel32 code 55)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf,
      StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data (place_f_400980.pc code 435) 0x48 (by kernel_decide) 0 (.rip (place_f_400980.rel32 code 55)) (by kernel_decide) (by kernel_decide) (by kernel_decide))) tsc pf⟩

theorem MainRipStore.writes (row : MainRipStore) (t : KernelState) :
    (row.effect t).writes = writesAt row.pc t row.location.body := by
  cases row <;> kernel_rfl

theorem MainRipStore.advance (row : MainRipStore) (t : KernelState) :
    (row.effect t).rip = row.pc + BitVec.ofNat 64 row.bytes.length := by
  cases row <;> kernel_rfl

end ProvableZdr.Gate.Proof.GateCase
