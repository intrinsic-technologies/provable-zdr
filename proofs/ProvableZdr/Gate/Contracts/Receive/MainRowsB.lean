import ProvableZdr.Gate.Contracts.Receive.MainRowsA
import ProvableZdr.Gate.Contracts.Receive.WeightsRowsA

/-! # Certified straight-line rows for `gate_main` (part B: `0x400f07..0x40118a`), indirect jumps,
and static partition/safety tables for `MainStackInv`. -/

namespace ProvableZdr.Gate.Proof.Receive.MainRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup CryptoBridge

local macro "effect_400980 " pc:num "," bytes:term "," len:num "," blk:num "," idx:num "," body:term "," depth:num "," step:term "," exactModel:term : term =>
  `(GateEffectSite.ofModels $pc $bytes
      ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,$blk,$idx,($body Img.place_f_400980)⟩
      $step $exactModel (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact lifted_pre g,$depth) (by intro s; rfl))

noncomputable def row400f07 : GateEffectSite :=
  effect_400980 0x400f07, [0xc6, 0x00, 0x00], 3, 106, 300, Img.Fn.f_400980.b106, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f07 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f07 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f0a : GateEffectSite :=
  effect_400980 0x400f0a, [0xc6, 0x40, 0x01, 0x00], 4, 106, 301, Img.Fn.f_400980.b106, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f0a (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f0a (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f0e : GateEffectSite :=
  effect_400980 0x400f0e, [0xc6, 0x40, 0x02, 0x00], 4, 106, 302, Img.Fn.f_400980.b106, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f0e (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f0e (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f12 : GateEffectSite :=
  effect_400980 0x400f12, [0xc6, 0x40, 0x03, 0x00], 4, 106, 303, Img.Fn.f_400980.b106, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f12 (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f12 (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f16 : GateEffectSite :=
  effect_400980 0x400f16, [0xc6, 0x40, 0x04, 0x00], 4, 106, 304, Img.Fn.f_400980.b106, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f16 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f16 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f1a : GateEffectSite :=
  effect_400980 0x400f1a, [0xc6, 0x40, 0x05, 0x00], 4, 106, 305, Img.Fn.f_400980.b106, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f1a (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f1a (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f1e : GateEffectSite :=
  effect_400980 0x400f1e, [0xc6, 0x40, 0x06, 0x00], 4, 106, 306, Img.Fn.f_400980.b106, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f1e (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f1e (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f22 : GateEffectSite :=
  effect_400980 0x400f22, [0xc6, 0x40, 0x07, 0x00], 4, 106, 307, Img.Fn.f_400980.b106, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400f22 (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400f22 (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row400f26 : GateEffectSite :=
  effect_400980 0x400f26, [0x48, 0x83, 0xc0, 0x08], 4, 106, 308, Img.Fn.f_400980.b106, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x400f26 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x400f26 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f2a : GateEffectSite :=
  effect_400980 0x400f2a, [0x48, 0x39, 0xc8], 3, 106, 309, Img.Fn.f_400980.b106, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x400f2a 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x400f2a 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f2f : GateEffectSite :=
  effect_400980 0x400f2f, [0x48, 0x8b, 0x05, 0x82, 0x01, 0x05, 0x00], 7, 107, 311, Img.Fn.f_400980.b107, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400f2f 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 40)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400f2f 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 40)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400f36 : GateEffectSite :=
  effect_400980 0x400f36, [0x48, 0x89, 0x44, 0x24, 0x18], 5, 107, 312, Img.Fn.f_400980.b107, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x400f36 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d8 0x18)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x400f36 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d8 0x18)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400f3b : GateEffectSite :=
  effect_400980 0x400f3b, [0x48, 0x8b, 0x05, 0x6e, 0x01, 0x05, 0x00], 7, 107, 313, Img.Fn.f_400980.b107, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400f3b 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 41)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400f3b 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 41)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400f42 : GateEffectSite :=
  effect_400980 0x400f42, [0x48, 0x89, 0x44, 0x24, 0x10], 5, 107, 314, Img.Fn.f_400980.b107, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x400f42 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x400f42 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400f47 : GateEffectSite :=
  effect_400980 0x400f47, [0x4c, 0x8d, 0x7c, 0x24, 0x10], 5, 107, 315, Img.Fn.f_400980.b107, 7,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x400f47 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x400f47 0x4c (by decide +kernel) 7 (.sib 4 none 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f4c : GateEffectSite :=
  effect_400980 0x400f4c, [0xbf, 0x01, 0x00, 0x00, 0x00], 5, 108, 316, Img.Fn.f_400980.b108, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400f4c 0xbf (by decide +kernel) 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400f4c 0xbf (by decide +kernel) 0x1) tsc pf))

noncomputable def row400f51 : GateEffectSite :=
  effect_400980 0x400f51, [0x4c, 0x89, 0xfe], 3, 108, 317, Img.Fn.f_400980.b108, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400f51 0x4c 0xfe (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400f51 0x4c 0xfe (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f54 : GateEffectSite :=
  effect_400980 0x400f54, [0x31, 0xd2], 2, 108, 318, Img.Fn.f_400980.b108, 5,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x400f54 0xd2 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x400f54 0xd2 (by decide +kernel)) tsc pf))

noncomputable def row400f5b : GateEffectSite :=
  effect_400980 0x400f5b, [0x48, 0x83, 0xf8, 0xfc], 4, 109, 320, Img.Fn.f_400980.b109, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400f5b 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400f5b 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f61 : GateEffectSite :=
  effect_400980 0x400f61, [0x48, 0x85, 0xc0], 3, 110, 322, Img.Fn.f_400980.b110, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400f61 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400f61 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f6a : GateEffectSite :=
  effect_400980 0x400f6a, [0x48, 0x8b, 0x3d, 0x9f, 0xd0, 0x04, 0x00], 7, 111, 324, Img.Fn.f_400980.b111, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400f6a 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 43)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400f6a 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 43)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400f71 : GateEffectSite :=
  effect_400980 0x400f71, [0xba, 0x41, 0x36, 0x00, 0x00], 5, 111, 325, Img.Fn.f_400980.b111, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400f71 0xba (by decide +kernel) 0x3641) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400f71 0xba (by decide +kernel) 0x3641) tsc pf))

noncomputable def row400f76 : GateEffectSite :=
  effect_400980 0x400f76, [0x48, 0xc7, 0xc6, 0xe1, 0x10, 0x55, 0x00], 7, 111, 326, Img.Fn.f_400980.b111, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400f76 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400f76 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

noncomputable def row400f82 : GateEffectSite :=
  effect_400980 0x400f82, [0x48, 0x3d, 0x41, 0x36, 0x00, 0x00], 6, 112, 328, Img.Fn.f_400980.b112, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x400f82 0x48 0x3641 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x400f82 0x48 0x3641 (by decide +kernel)) tsc pf))

noncomputable def row400f8e : GateEffectSite :=
  effect_400980 0x400f8e, [0x48, 0x8b, 0x05, 0x3b, 0x01, 0x15, 0x00], 7, 113, 330, Img.Fn.f_400980.b113, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x400f8e 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 45)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x400f8e 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 45)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400f95 : GateEffectSite :=
  effect_400980 0x400f95, [0x48, 0x83, 0xf8, 0xff], 4, 113, 331, Img.Fn.f_400980.b113, 3,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400f95 0x48 0xf8 0xff (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400f95 0x48 0xf8 0xff (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400f9f : GateEffectSite :=
  effect_400980 0x400f9f, [0x48, 0xff, 0xc0], 3, 114, 333, Img.Fn.f_400980.b114, 1,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x400f9f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x400f9f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400fa2 : GateEffectSite :=
  effect_400980 0x400fa2, [0x48, 0x89, 0x05, 0x27, 0x01, 0x15, 0x00], 7, 114, 334, Img.Fn.f_400980.b114, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x400fa2 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 46)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x400fa2 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 46)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400fae : GateEffectSite :=
  effect_400980 0x400fae, [0x41, 0x83, 0xfc, 0x04], 4, 115, 336, Img.Fn.f_400980.b115, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x400fae 0x41 0xfc 0x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x400fae 0x41 0xfc 0x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400fb8 : GateEffectSite :=
  effect_400980 0x400fb8, [0x48, 0xc7, 0xc7, 0x40, 0xe0, 0x44, 0x00], 7, 116, 338, Img.Fn.f_400980.b116, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400fb8 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400fb8 0x48 0xc7 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e040) tsc pf))

noncomputable def row400fbf : GateEffectSite :=
  effect_400980 0x400fbf, [0x48, 0xc7, 0xc6, 0x08, 0xe0, 0x44, 0x00], 7, 116, 339, Img.Fn.f_400980.b116, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x400fbf 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x400fbf 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x44e008) tsc pf))

noncomputable def row400fc6 : GateEffectSite :=
  effect_400980 0x400fc6, [0xba, 0x04, 0x00, 0x00, 0x00], 5, 116, 340, Img.Fn.f_400980.b116, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x400fc6 0xba (by decide +kernel) 0x4) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x400fc6 0xba (by decide +kernel) 0x4) tsc pf))

noncomputable def row400fcb : GateEffectSite :=
  effect_400980 0x400fcb, [0x4c, 0x89, 0xf1], 3, 116, 341, Img.Fn.f_400980.b116, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x400fcb 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x400fcb 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400fd3 : GateEffectSite :=
  effect_400980 0x400fd3, [0x48, 0x85, 0xc0], 3, 117, 343, Img.Fn.f_400980.b117, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x400fd3 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x400fd3 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400fe1 : GateEffectSite :=
  effect_400980 0x400fe1, [0x48, 0x83, 0xf8, 0xfc], 4, 119, 346, Img.Fn.f_400980.b119, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x400fe1 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x400fe1 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row400fe7 : GateEffectSite :=
  effect_400980 0x400fe7, [0x48, 0x3d, 0xff, 0xff, 0xff, 0x7f], 6, 120, 348, Img.Fn.f_400980.b120, 2,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x400fe7 0x48 0x7fffffff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x400fe7 0x48 0x7fffffff (by decide +kernel)) tsc pf))

noncomputable def row400ff3 : GateEffectSite :=
  effect_400980 0x400ff3, [0x89, 0x05, 0xe3, 0x00, 0x15, 0x00], 6, 121, 350, Img.Fn.f_400980.b121, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_r32_low_effect_step_data 0x400ff3 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 49)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_r32_low_effect_exact_data 0x400ff3 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 49)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row400ff9 : GateEffectSite :=
  effect_400980 0x400ff9, [0xc6, 0x05, 0xe0, 0x00, 0x15, 0x00, 0x02], 7, 121, 351, Img.Fn.f_400980.b121, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x400ff9 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 50)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x2)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x400ff9 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 50)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x2)) tsc pf))

noncomputable def row401005 : GateEffectSite :=
  effect_400980 0x401005, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 122, 353, Img.Fn.f_400980.b122, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x401005 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x401005 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40100c : GateEffectSite :=
  effect_400980 0x40100c, [0x4c, 0x89, 0xf1], 3, 123, 355, Img.Fn.f_400980.b123, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40100c 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40100c 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40100f : GateEffectSite :=
  effect_400980 0x40100f, [0x48, 0xc7, 0xc0, 0xc0, 0x10, 0x45, 0x00], 7, 123, 356, Img.Fn.f_400980.b123, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x40100f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x40100f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

noncomputable def row401016 : GateEffectSite :=
  effect_400980 0x401016, [0x48, 0x83, 0xe1, 0x07], 4, 123, 357, Img.Fn.f_400980.b123, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x401016 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x401016 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40101c : GateEffectSite :=
  effect_400980 0x40101c, [0xc6, 0x00, 0x00], 3, 124, 359, Img.Fn.f_400980.b124, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40101c (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40101c (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40101f : GateEffectSite :=
  effect_400980 0x40101f, [0x48, 0xff, 0xc0], 3, 124, 360, Img.Fn.f_400980.b124, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x40101f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x40101f 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401022 : GateEffectSite :=
  effect_400980 0x401022, [0x48, 0xff, 0xc9], 3, 124, 361, Img.Fn.f_400980.b124, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x401022 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x401022 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401027 : GateEffectSite :=
  effect_400980 0x401027, [0x41, 0x83, 0xfe, 0x08], 4, 125, 363, Img.Fn.f_400980.b125, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x401027 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x401027 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40102d : GateEffectSite :=
  effect_400980 0x40102d, [0x49, 0x8d, 0x8e, 0xc0, 0x10, 0x45, 0x00], 7, 126, 365, Img.Fn.f_400980.b126, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x40102d 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x40102d 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401034 : GateEffectSite :=
  effect_400980 0x401034, [0xc6, 0x00, 0x00], 3, 127, 366, Img.Fn.f_400980.b127, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401034 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401034 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401037 : GateEffectSite :=
  effect_400980 0x401037, [0xc6, 0x40, 0x01, 0x00], 4, 127, 367, Img.Fn.f_400980.b127, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401037 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401037 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40103b : GateEffectSite :=
  effect_400980 0x40103b, [0xc6, 0x40, 0x02, 0x00], 4, 127, 368, Img.Fn.f_400980.b127, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40103b (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40103b (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40103f : GateEffectSite :=
  effect_400980 0x40103f, [0xc6, 0x40, 0x03, 0x00], 4, 127, 369, Img.Fn.f_400980.b127, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40103f (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40103f (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401043 : GateEffectSite :=
  effect_400980 0x401043, [0xc6, 0x40, 0x04, 0x00], 4, 127, 370, Img.Fn.f_400980.b127, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401043 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401043 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401047 : GateEffectSite :=
  effect_400980 0x401047, [0xc6, 0x40, 0x05, 0x00], 4, 127, 371, Img.Fn.f_400980.b127, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401047 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401047 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40104b : GateEffectSite :=
  effect_400980 0x40104b, [0xc6, 0x40, 0x06, 0x00], 4, 127, 372, Img.Fn.f_400980.b127, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40104b (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40104b (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40104f : GateEffectSite :=
  effect_400980 0x40104f, [0xc6, 0x40, 0x07, 0x00], 4, 127, 373, Img.Fn.f_400980.b127, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40104f (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40104f (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401053 : GateEffectSite :=
  effect_400980 0x401053, [0x48, 0x83, 0xc0, 0x08], 4, 127, 374, Img.Fn.f_400980.b127, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x401053 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x401053 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401057 : GateEffectSite :=
  effect_400980 0x401057, [0x48, 0x39, 0xc8], 3, 127, 375, Img.Fn.f_400980.b127, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x401057 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x401057 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40105c : GateEffectSite :=
  effect_400980 0x40105c, [0xb8, 0x5a, 0x47, 0x31, 0x84], 5, 128, 377, Img.Fn.f_400980.b128, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40105c 0xb8 (by decide +kernel) 0x8431475a) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40105c 0xb8 (by decide +kernel) 0x8431475a) tsc pf))

noncomputable def row401061 : GateEffectSite :=
  effect_400980 0x401061, [0x48, 0x89, 0x05, 0x79, 0x00, 0x15, 0x00], 7, 128, 378, Img.Fn.f_400980.b128, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x401061 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 51)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x401061 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 51)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row401068 : GateEffectSite :=
  effect_400980 0x401068, [0x48, 0x8b, 0x3d, 0xa1, 0xcf, 0x04, 0x00], 7, 128, 379, Img.Fn.f_400980.b128, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x401068 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 52)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x401068 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 52)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row40106f : GateEffectSite :=
  effect_400980 0x40106f, [0xba, 0x08, 0x00, 0x00, 0x00], 5, 128, 380, Img.Fn.f_400980.b128, 6,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40106f 0xba (by decide +kernel) 0x8) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40106f 0xba (by decide +kernel) 0x8) tsc pf))

noncomputable def row401074 : GateEffectSite :=
  effect_400980 0x401074, [0x48, 0xc7, 0xc6, 0xe1, 0x10, 0x55, 0x00], 7, 128, 381, Img.Fn.f_400980.b128, 8,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x401074 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x401074 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

noncomputable def row401080 : GateEffectSite :=
  effect_400980 0x401080, [0x48, 0x83, 0xf8, 0x08], 4, 129, 383, Img.Fn.f_400980.b129, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x401080 0x48 0xf8 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x401080 0x48 0xf8 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40108a : GateEffectSite :=
  effect_400980 0x40108a, [0x48, 0xc7, 0xc0, 0xe1, 0x10, 0x55, 0x00], 7, 130, 385, Img.Fn.f_400980.b130, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x40108a 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x40108a 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

noncomputable def row401091 : GateEffectSite :=
  effect_400980 0x401091, [0xc6, 0x00, 0x00], 3, 131, 386, Img.Fn.f_400980.b131, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401091 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401091 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401094 : GateEffectSite :=
  effect_400980 0x401094, [0xc6, 0x40, 0x01, 0x00], 4, 131, 387, Img.Fn.f_400980.b131, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401094 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401094 (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401098 : GateEffectSite :=
  effect_400980 0x401098, [0xc6, 0x40, 0x02, 0x00], 4, 131, 388, Img.Fn.f_400980.b131, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401098 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401098 (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40109c : GateEffectSite :=
  effect_400980 0x40109c, [0xc6, 0x40, 0x03, 0x00], 4, 131, 389, Img.Fn.f_400980.b131, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40109c (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40109c (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010a0 : GateEffectSite :=
  effect_400980 0x4010a0, [0xc6, 0x40, 0x04, 0x00], 4, 131, 390, Img.Fn.f_400980.b131, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010a0 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010a0 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010a4 : GateEffectSite :=
  effect_400980 0x4010a4, [0xc6, 0x40, 0x05, 0x00], 4, 131, 391, Img.Fn.f_400980.b131, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010a4 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010a4 (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010a8 : GateEffectSite :=
  effect_400980 0x4010a8, [0xc6, 0x40, 0x06, 0x00], 4, 131, 392, Img.Fn.f_400980.b131, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010a8 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010a8 (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010ac : GateEffectSite :=
  effect_400980 0x4010ac, [0xc6, 0x40, 0x07, 0x00], 4, 131, 393, Img.Fn.f_400980.b131, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010ac (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010ac (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010b0 : GateEffectSite :=
  effect_400980 0x4010b0, [0xc6, 0x40, 0x08, 0x00], 4, 131, 394, Img.Fn.f_400980.b131, 8,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010b0 (.base 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010b0 (.base 0 (.d8 0x8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010b4 : GateEffectSite :=
  effect_400980 0x4010b4, [0xc6, 0x40, 0x09, 0x00], 4, 131, 395, Img.Fn.f_400980.b131, 9,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010b4 (.base 0 (.d8 0x9)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010b4 (.base 0 (.d8 0x9)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010b8 : GateEffectSite :=
  effect_400980 0x4010b8, [0xc6, 0x40, 0x0a, 0x00], 4, 131, 396, Img.Fn.f_400980.b131, 10,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010b8 (.base 0 (.d8 0xa)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010b8 (.base 0 (.d8 0xa)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010bc : GateEffectSite :=
  effect_400980 0x4010bc, [0xc6, 0x40, 0x0b, 0x00], 4, 131, 397, Img.Fn.f_400980.b131, 11,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010bc (.base 0 (.d8 0xb)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010bc (.base 0 (.d8 0xb)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010c0 : GateEffectSite :=
  effect_400980 0x4010c0, [0xc6, 0x40, 0x0c, 0x00], 4, 131, 398, Img.Fn.f_400980.b131, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010c0 (.base 0 (.d8 0xc)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010c0 (.base 0 (.d8 0xc)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010c8 : GateEffectSite :=
  effect_400980 0x4010c8, [0xc6, 0x40, 0x0e, 0x00], 4, 131, 400, Img.Fn.f_400980.b131, 14,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010c8 (.base 0 (.d8 0xe)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010c8 (.base 0 (.d8 0xe)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010cc : GateEffectSite :=
  effect_400980 0x4010cc, [0xc6, 0x40, 0x0f, 0x00], 4, 131, 401, Img.Fn.f_400980.b131, 15,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010cc (.base 0 (.d8 0xf)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010cc (.base 0 (.d8 0xf)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010d0 : GateEffectSite :=
  effect_400980 0x4010d0, [0xc6, 0x40, 0x10, 0x00], 4, 131, 402, Img.Fn.f_400980.b131, 16,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010d0 (.base 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010d0 (.base 0 (.d8 0x10)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010d4 : GateEffectSite :=
  effect_400980 0x4010d4, [0xc6, 0x40, 0x11, 0x00], 4, 131, 403, Img.Fn.f_400980.b131, 17,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010d4 (.base 0 (.d8 0x11)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010d4 (.base 0 (.d8 0x11)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010d8 : GateEffectSite :=
  effect_400980 0x4010d8, [0xc6, 0x40, 0x12, 0x00], 4, 131, 404, Img.Fn.f_400980.b131, 18,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010d8 (.base 0 (.d8 0x12)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010d8 (.base 0 (.d8 0x12)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010dc : GateEffectSite :=
  effect_400980 0x4010dc, [0x48, 0x83, 0xc0, 0x13], 4, 131, 405, Img.Fn.f_400980.b131, 20,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4010dc 0x48 0xc0 0x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4010dc 0x48 0xc0 0x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4010e0 : GateEffectSite :=
  effect_400980 0x4010e0, [0x48, 0x3d, 0x22, 0x47, 0x55, 0x00], 6, 131, 406, Img.Fn.f_400980.b131, 22,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x4010e0 0x48 0x554722 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x4010e0 0x48 0x554722 (by decide +kernel)) tsc pf))

noncomputable def row4010e8 : GateEffectSite :=
  effect_400980 0x4010e8, [0x83, 0x7c, 0x24, 0x04, 0x00], 5, 132, 408, Img.Fn.f_400980.b132, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (cmp_m32_imm8_effect_step_data 0x4010e8 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (cmp_m32_imm8_effect_exact_data 0x4010e8 (.sib 4 none 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row4010ef : GateEffectSite :=
  effect_400980 0x4010ef, [0x4c, 0x89, 0xf1], 3, 133, 410, Img.Fn.f_400980.b133, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4010ef 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4010ef 0x4c 0xf1 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4010f2 : GateEffectSite :=
  effect_400980 0x4010f2, [0x48, 0xc7, 0xc0, 0xc0, 0x10, 0x45, 0x00], 7, 133, 411, Img.Fn.f_400980.b133, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x4010f2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x4010f2 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4510c0) tsc pf))

noncomputable def row4010f9 : GateEffectSite :=
  effect_400980 0x4010f9, [0x48, 0x83, 0xe1, 0x07], 4, 133, 412, Img.Fn.f_400980.b133, 6,
    (fun tsc pf => (StepEffectAt.of_model (and_r64_imm8_effect_step 0x4010f9 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (and_r64_imm8_effect_exact 0x4010f9 0x48 0xe1 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row4010ff : GateEffectSite :=
  effect_400980 0x4010ff, [0xc6, 0x00, 0x00], 3, 134, 414, Img.Fn.f_400980.b134, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4010ff (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4010ff (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401102 : GateEffectSite :=
  effect_400980 0x401102, [0x48, 0xff, 0xc0], 3, 134, 415, Img.Fn.f_400980.b134, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x401102 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x401102 0x48 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401105 : GateEffectSite :=
  effect_400980 0x401105, [0x48, 0xff, 0xc9], 3, 134, 416, Img.Fn.f_400980.b134, 5,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x401105 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x401105 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40110a : GateEffectSite :=
  effect_400980 0x40110a, [0x41, 0x83, 0xfe, 0x08], 4, 135, 418, Img.Fn.f_400980.b135, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm8_rex_effect_step 0x40110a 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm8_rex_effect_exact 0x40110a 0x41 0xfe 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401110 : GateEffectSite :=
  effect_400980 0x401110, [0x49, 0x8d, 0x8e, 0xc0, 0x10, 0x45, 0x00], 7, 136, 420, Img.Fn.f_400980.b136, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x401110 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x401110 0x49 (by decide +kernel) 1 (.base 14 (.d32 0x4510c0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401117 : GateEffectSite :=
  effect_400980 0x401117, [0xc6, 0x00, 0x00], 3, 137, 421, Img.Fn.f_400980.b137, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401117 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401117 (.base 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40111a : GateEffectSite :=
  effect_400980 0x40111a, [0xc6, 0x40, 0x01, 0x00], 4, 137, 422, Img.Fn.f_400980.b137, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40111a (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40111a (.base 0 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40111e : GateEffectSite :=
  effect_400980 0x40111e, [0xc6, 0x40, 0x02, 0x00], 4, 137, 423, Img.Fn.f_400980.b137, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40111e (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40111e (.base 0 (.d8 0x2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401122 : GateEffectSite :=
  effect_400980 0x401122, [0xc6, 0x40, 0x03, 0x00], 4, 137, 424, Img.Fn.f_400980.b137, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401122 (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401122 (.base 0 (.d8 0x3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401126 : GateEffectSite :=
  effect_400980 0x401126, [0xc6, 0x40, 0x04, 0x00], 4, 137, 425, Img.Fn.f_400980.b137, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401126 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401126 (.base 0 (.d8 0x4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40112a : GateEffectSite :=
  effect_400980 0x40112a, [0xc6, 0x40, 0x05, 0x00], 4, 137, 426, Img.Fn.f_400980.b137, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40112a (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40112a (.base 0 (.d8 0x5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row40112e : GateEffectSite :=
  effect_400980 0x40112e, [0xc6, 0x40, 0x06, 0x00], 4, 137, 427, Img.Fn.f_400980.b137, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x40112e (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x40112e (.base 0 (.d8 0x6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401132 : GateEffectSite :=
  effect_400980 0x401132, [0xc6, 0x40, 0x07, 0x00], 4, 137, 428, Img.Fn.f_400980.b137, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x401132 (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x401132 (.base 0 (.d8 0x7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def row401136 : GateEffectSite :=
  effect_400980 0x401136, [0x48, 0x83, 0xc0, 0x08], 4, 137, 429, Img.Fn.f_400980.b137, 9,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x401136 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x401136 0x48 0xc0 0x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40113a : GateEffectSite :=
  effect_400980 0x40113a, [0x48, 0x39, 0xc8], 3, 137, 430, Img.Fn.f_400980.b137, 11,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x40113a 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x40113a 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row40113f : GateEffectSite :=
  effect_400980 0x40113f, [0x4c, 0x8b, 0x3d, 0xca, 0xce, 0x04, 0x00], 7, 138, 432, Img.Fn.f_400980.b138, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x40113f 0x4c (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 54)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x40113f 0x4c (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 54)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row40114b : GateEffectSite :=
  effect_400980 0x40114b, [0xb8, 0x5a, 0x47, 0x31, 0x84], 5, 139, 434, Img.Fn.f_400980.b139, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40114b 0xb8 (by decide +kernel) 0x8431475a) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40114b 0xb8 (by decide +kernel) 0x8431475a) tsc pf))

noncomputable def row401150 : GateEffectSite :=
  effect_400980 0x401150, [0x48, 0x89, 0x05, 0x8a, 0xff, 0x14, 0x00], 7, 139, 435, Img.Fn.f_400980.b139, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x401150 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 55)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x401150 0x48 (by decide +kernel) 0 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 55)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row401157 : GateEffectSite :=
  effect_400980 0x401157, [0x48, 0x8b, 0x3d, 0xb2, 0xce, 0x04, 0x00], 7, 139, 436, Img.Fn.f_400980.b139, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x401157 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 56)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x401157 0x48 (by decide +kernel) 7 (.rip (Img.place_f_400980.rel32 Img.Fn.f_400980.code 56)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def row40115e : GateEffectSite :=
  effect_400980 0x40115e, [0xba, 0x08, 0x00, 0x00, 0x00], 5, 139, 437, Img.Fn.f_400980.b139, 6,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x40115e 0xba (by decide +kernel) 0x8) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x40115e 0xba (by decide +kernel) 0x8) tsc pf))

noncomputable def row401163 : GateEffectSite :=
  effect_400980 0x401163, [0x48, 0xc7, 0xc6, 0xe1, 0x10, 0x55, 0x00], 7, 139, 438, Img.Fn.f_400980.b139, 8,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_imm32_effect_step 0x401163 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_imm32_effect_exact 0x401163 0x48 0xc6 (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x5510e1) tsc pf))

noncomputable def row401174 : GateEffectSite :=
  effect_400980 0x401174, [0xba, 0x10, 0x00, 0x10, 0x00], 5, 141, 441, Img.Fn.f_400980.b141, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401174 0xba (by decide +kernel) 0x100010) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401174 0xba (by decide +kernel) 0x100010) tsc pf))

noncomputable def row401179 : GateEffectSite :=
  effect_400980 0x401179, [0x31, 0xff], 2, 141, 442, Img.Fn.f_400980.b141, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x401179 0xff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x401179 0xff (by decide +kernel)) tsc pf))

noncomputable def row40117b : GateEffectSite :=
  effect_400980 0x40117b, [0x4c, 0x89, 0xf6], 3, 141, 443, Img.Fn.f_400980.b141, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40117b 0x4c 0xf6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40117b 0x4c 0xf6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def row401183 : GateEffectSite :=
  effect_400980 0x401183, [0xba, 0x41, 0x36, 0x00, 0x00], 5, 142, 445, Img.Fn.f_400980.b142, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x401183 0xba (by decide +kernel) 0x3641) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x401183 0xba (by decide +kernel) 0x3641) tsc pf))

noncomputable def row401188 : GateEffectSite :=
  effect_400980 0x401188, [0x31, 0xff], 2, 142, 446, Img.Fn.f_400980.b142, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x401188 0xff (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x401188 0xff (by decide +kernel)) tsc pf))

noncomputable def row40118a : GateEffectSite :=
  effect_400980 0x40118a, [0x4c, 0x89, 0xfe], 3, 142, 447, Img.Fn.f_400980.b142, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40118a 0x4c 0xfe (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40118a 0x4c 0xfe (by decide +kernel) (by decide +kernel)) tsc pf))

def bodyP2PCs : List (BitVec 64) := [0x400f07, 0x400f0a, 0x400f0e, 0x400f12, 0x400f16, 0x400f1a, 0x400f1e, 0x400f22, 0x400f26, 0x400f2a, 0x400f2f, 0x400f36, 0x400f3b, 0x400f42, 0x400f47, 0x400f4c, 0x400f51, 0x400f54, 0x400f5b, 0x400f61, 0x400f6a, 0x400f71, 0x400f76, 0x400f82, 0x400f8e, 0x400f95, 0x400f9f, 0x400fa2, 0x400fae, 0x400fb8, 0x400fbf, 0x400fc6, 0x400fcb, 0x400fd3, 0x400fe1, 0x400fe7, 0x400ff3, 0x400ff9, 0x401005, 0x40100c, 0x40100f, 0x401016, 0x40101c, 0x40101f, 0x401022, 0x401027, 0x40102d, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043, 0x401047, 0x40104b, 0x40104f, 0x401053, 0x401057, 0x40105c, 0x401061, 0x401068, 0x40106f, 0x401074, 0x401080, 0x40108a, 0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0, 0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4, 0x4010d8, 0x4010dc, 0x4010e0, 0x4010e8, 0x4010ef, 0x4010f2, 0x4010f9, 0x4010ff, 0x401102, 0x401105, 0x40110a, 0x401110, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e, 0x401132, 0x401136, 0x40113a, 0x40113f, 0x40114b, 0x401150, 0x401157, 0x40115e, 0x401163, 0x401174, 0x401179, 0x40117b, 0x401183, 0x401188, 0x40118a, 0x4010c4]

theorem bodyP2_step {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (hMem : s.RIP ∈ bodyP2PCs) (step : Engine.step P s (.run i) = .next u es) :
    MainBodyStepOut s u i es := by
  simp only [bodyP2PCs, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc | pc
  · exact body_row_step row400f07 0x400f0a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f0a 0x400f0e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f0e 0x400f12 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f12 0x400f16 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f16 0x400f1a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f1a 0x400f1e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f1e 0x400f22 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f22 0x400f26 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f26 0x400f2a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f2a 0x400f2d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f2f 0x400f36 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f36 0x400f3b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f3b 0x400f42 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f42 0x400f47 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f47 0x400f4c m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f4c 0x400f51 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f51 0x400f54 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f54 0x400f56 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f5b 0x400f5f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f61 0x400f64 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f6a 0x400f71 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f71 0x400f76 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f76 0x400f7d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f82 0x400f88 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f8e 0x400f95 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f95 0x400f99 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400f9f 0x400fa2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fa2 0x400fa9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fae 0x400fb2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fb8 0x400fbf m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fbf 0x400fc6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fc6 0x400fcb m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fcb 0x400fce m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fd3 0x400fd6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fe1 0x400fe5 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400fe7 0x400fed m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ff3 0x400ff9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row400ff9 0x401000 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401005 0x40100a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40100c 0x40100f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40100f 0x401016 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401016 0x40101a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40101c 0x40101f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40101f 0x401022 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401022 0x401025 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401027 0x40102b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40102d 0x401034 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401034 0x401037 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401037 0x40103b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40103b 0x40103f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40103f 0x401043 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401043 0x401047 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401047 0x40104b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40104b 0x40104f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40104f 0x401053 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401053 0x401057 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401057 0x40105a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40105c 0x401061 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401061 0x401068 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401068 0x40106f m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40106f 0x401074 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401074 0x40107b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401080 0x401084 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40108a 0x401091 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401091 0x401094 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401094 0x401098 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401098 0x40109c m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40109c 0x4010a0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010a0 0x4010a4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010a4 0x4010a8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010a8 0x4010ac m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010ac 0x4010b0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010b0 0x4010b4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010b4 0x4010b8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010b8 0x4010bc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010bc 0x4010c0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010c0 0x4010c4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010c8 0x4010cc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010cc 0x4010d0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010d0 0x4010d4 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010d4 0x4010d8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010d8 0x4010dc m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010dc 0x4010e0 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010e0 0x4010e6 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010e8 0x4010ed m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010ef 0x4010f2 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010f2 0x4010f9 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010f9 0x4010fd m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row4010ff 0x401102 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401102 0x401105 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401105 0x401108 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40110a 0x40110e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401110 0x401117 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401117 0x40111a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40111a 0x40111e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40111e 0x401122 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401122 0x401126 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401126 0x40112a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40112a 0x40112e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40112e 0x401132 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401132 0x401136 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401136 0x40113a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40113a 0x40113d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40113f 0x401146 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40114b 0x401150 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401150 0x401157 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401157 0x40115e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40115e 0x401163 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401163 0x40116a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401174 0x401179 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401179 0x40117b m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40117b 0x40117e m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401183 0x401188 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row401188 0x40118a m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step row40118a 0x40118d m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)
  · exact body_row_step WeightsRowsA.row4010c4 0x4010c8 m active pc step (fun _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide) (by decide)

def bodyStraightPCs : List (BitVec 64) := bodyP0PCs ++ bodyP1PCs ++ bodyP2PCs

theorem step_body_straight {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (hMem : s.RIP ∈ bodyStraightPCs) (step : Engine.step P s (.run i) = .next u es) :
    MainBodyStepOut s u i es := by
  simp only [bodyStraightPCs, List.mem_append] at hMem
  rcases hMem with (h0 | h1) | h2
  · exact bodyP0_step m active h0 step
  · exact bodyP1_step m active h1 step
  · exact bodyP2_step m active h2 step

noncomputable def site400bd7 : GateEffectSite :=
  GateEffectSite.ofModels 0x400bd7 [0xff,0x24,0xc5,0x0,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,39,129,Img.Fn.f_400980.b39 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400bd7 (.abs (some 0) 3 0x407000) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400bd7 (.abs (some 0) 3 0x407000) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xbd7 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

noncomputable def site400c02 : GateEffectSite :=
  GateEffectSite.ofModels 0x400c02 [0xff,0x24,0xc5,0x30,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,43,136,Img.Fn.f_400980.b43 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400c02 (.abs (some 0) 3 0x407030) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400c02 (.abs (some 0) 3 0x407030) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xc02 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

noncomputable def site400d21 : GateEffectSite :=
  GateEffectSite.ofModels 0x400d21 [0xff,0x24,0xc5,0x58,0x70,0x40,0x0]
    ⟨⟨Img.Fn.f_400980.fn,Img.place_f_400980⟩,72,194,Img.Fn.f_400980.b72 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400d21 (.abs (some 0) 3 0x407058) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400d21 (.abs (some 0) 3 0x407058) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xd21 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g,1) (by intro s; rfl)

theorem step_body_indirect {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (hInd : s.RIP ∈ [0x400bd7, 0x400c02, 0x400d21])
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.regValue .rsp = s.regValue .rsp ∧
      stackChange ⟨s, .run i, u, es⟩ = .keep := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hInd
  rcases hInd with pc | pc | pc
  · obtain ⟨holds, ext⟩ := site400bd7.step m active pc step
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      holds.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [Component.rip]; decide) rfl,
      stackChange_of_keepPC (by rw [pc]; decide +kernel)⟩
  · obtain ⟨holds, ext⟩ := site400c02.step m active pc step
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      holds.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [Component.rip]; decide) rfl,
      stackChange_of_keepPC (by rw [pc]; decide +kernel)⟩
  · obtain ⟨holds, ext⟩ := site400d21.step m active pc step
    exact ⟨selected_of_tables active (by unfold KernelTables; rw [ext]),
      holds.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [Component.rip]; decide) rfl,
      stackChange_of_keepPC (by rw [pc]; decide +kernel)⟩

def bodyStraightNat : List Nat := bodyStraightPCs.map BitVec.toNat

set_option maxRecDepth 16384 in
theorem mainBody_partition :
    (List.range (0x4011a0 - 0x40098e)).all (fun off =>
      let pc := 0x40098e + off
      if !ReleasePC.reached pc || (0x4009a6 ≤ pc && pc ≤ 0x4009b4) then true
      else pc ∈ bodyStraightNat || pc ∈ [0x400bd7, 0x400c02, 0x400d21] ||
        (gateCallLength pc == some 5) || (jumpAt pc).isSome) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem mainBody_jumps_safe :
    (List.range (0x4011a0 - 0x40098e)).all (fun off =>
      let pc := 0x40098e + off
      if !ReleasePC.reached pc || (0x4009a6 ≤ pc && pc ≤ 0x4009b4) then true
      else match jumpAt pc with
        | none => true
        | some f =>
          let t := (f.target (BitVec.ofNat 64 pc)).toNat
          let fl := (BitVec.add (BitVec.ofNat 64 pc) (BitVec.ofNat 64 f.length)).toNat
          f.check (BitVec.ofNat 64 pc) && gateKeepsFrames pc &&
            t != 0x40000a && !(0x400980 ≤ t && t ≤ 0x40098a) &&
            fl != 0x40000a && !(0x400980 ≤ fl && fl ≤ 0x40098a)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem mainBody_calls_safe :
    (List.range (0x4011a0 - 0x40098e)).all (fun off =>
      let pc := 0x40098e + off
      if !ReleasePC.reached pc || (0x4009a6 ≤ pc && pc ≤ 0x4009b4) then true
      else if gateCallLength pc != some 5 then true
      else match relativeBranchAt pc with
        | none => false
        | some tgt =>
          (tgt.toNat < 0x400980 || 0x4011a0 ≤ tgt.toNat) && tgt.toNat != 0x40000a) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem epilogue_reached_pcs :
    (List.range (0x4009b5 - 0x4009a6)).all (fun off =>
      let pc := 0x4009a6 + off
      if !ReleasePC.reached pc then true
      else pc ∈ [0x4009a6, 0x4009aa, 0x4009ab, 0x4009ad, 0x4009af, 0x4009b1, 0x4009b3, 0x4009b4]) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem prologue_reached_pcs :
    (List.range (0x40098e - 0x400980)).all (fun off =>
      let pc := 0x400980 + off
      if !ReleasePC.reached pc then true
      else pc ∈ [0x400980, 0x400981, 0x400983, 0x400985, 0x400987, 0x400989, 0x40098a]) = true := by
  decide +kernel

end ProvableZdr.Gate.Proof.Receive.MainRows
