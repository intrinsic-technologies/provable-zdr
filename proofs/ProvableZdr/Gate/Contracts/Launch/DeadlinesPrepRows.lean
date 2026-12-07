import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepRbx
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Add.Generated.Imm8.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Call.Triple
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Cmp.Generated.AccImm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm32.Triple
import X86Proofs.Instructions.Cmp.Generated.Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Cmp.Generated.RR.Triple
import X86Proofs.Instructions.Dec.Generated.R.Triple
import X86Proofs.Instructions.Inc.Generated.R.Triple
import X86Proofs.Instructions.Lea.Triple
import X86Proofs.Instructions.Mov.Generated.M8R8.Triple
import X86Proofs.Instructions.Mov.Generated.MImm32C7.Triple
import X86Proofs.Instructions.Mov.Generated.R8Imm8.Triple
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.MovLoad.Triple
import X86Proofs.Instructions.MovStore.Triple
import X86Proofs.Instructions.Movsxd.Generated.RM32.Triple
import X86Proofs.Instructions.Movzx.Generated.RM16.Triple
import X86Proofs.Instructions.Movzx.Generated.RM8.Triple
import X86Proofs.Instructions.Movzx.Generated.RR16.Triple
import X86Proofs.Instructions.Nop.Triple
import X86Proofs.Instructions.NopMem.Triple
import X86Proofs.Instructions.Or.Generated.R8.Triple
import X86Proofs.Instructions.Rol.Generated.R.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import X86Proofs.Instructions.Sub.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import X86Proofs.Instructions.Test.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple

/-! # Certified instruction rows and CALL helpers for the request-prep region (`0x402bdf..0x4036d3`)

Provides:
* `prepPCs`: the 152 instruction PCs of the request-prep region in `f_4011a0`
  (`0x402bdf..0x402d1b`, `0x4032c7..0x403415`, `0x4036a8..0x4036d3`).
* `prepRow*`: the 125 certified non-branch, non-call `DeadlinesGateSite` rows.
* `prep_memset1_call` (`0x402bfc`) and `prep_memset2_call` (`0x402c62`): indirect GOT calls to
  `memset` (`0x4066d0`) with exact return-slot and backing-store bounds.
* `prep_direct_call_step`: generic helper for the 5 direct calls (`0x402c16`, `0x402c2e`,
  `0x402c3f`, `0x403379`, `0x403409`) to `pipe2`, `write`, and `close`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-! ## Request-prep PC table (152 PCs) -/

def prepPCs : List Nat := [
  0x402bdf, 0x402be7, 0x402bee, 0x402bf5, 0x402bfa, 0x402bfc, 0x402c02, 0x402c0c,
  0x402c13, 0x402c16, 0x402c1b, 0x402c1e, 0x402c21, 0x402c27, 0x402c2e, 0x402c33,
  0x402c36, 0x402c3c, 0x402c3f, 0x402c44, 0x402c47, 0x402c4d, 0x402c55, 0x402c58,
  0x402c5d, 0x402c60, 0x402c62, 0x402c68, 0x402c6f, 0x402c71, 0x402c75, 0x402c78,
  0x402c7d, 0x402c82, 0x402c87, 0x402c8a, 0x402c8d, 0x402c93, 0x402c96, 0x402c9d,
  0x402ca1, 0x402ca8, 0x402caa, 0x402caf, 0x402cb0, 0x402cb7, 0x402cbd, 0x402cc1,
  0x402cc5, 0x402cc8, 0x402ccc, 0x402cd0, 0x402cd3, 0x402cd7, 0x402cdf, 0x402ce2,
  0x402ce5, 0x402ceb, 0x402cef, 0x402cf2, 0x402cf6, 0x402cfa, 0x402cfd, 0x402d01,
  0x402d09, 0x402d0d, 0x402d10, 0x402d13, 0x402d15, 0x402d18, 0x402d1b, 0x4032c7,
  0x4032cb, 0x4032d2, 0x4032d8, 0x4032e1, 0x4032e4, 0x4032eb, 0x4032ed, 0x4032f1,
  0x4032f4, 0x4032fa, 0x4032fd, 0x403300, 0x403302, 0x403305, 0x403307, 0x40330c,
  0x403310, 0x403317, 0x40331d, 0x403325, 0x403327, 0x40332b, 0x40332e, 0x403331,
  0x403334, 0x40333c, 0x40333f, 0x403342, 0x403345, 0x403347, 0x40334e, 0x403354,
  0x40335d, 0x403360, 0x403367, 0x403370, 0x403373, 0x403376, 0x403379, 0x40337e,
  0x403382, 0x403384, 0x403387, 0x40338a, 0x40338d, 0x403390, 0x403392, 0x403394,
  0x403397, 0x40339a, 0x40339c, 0x40339e, 0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8,
  0x4033c0, 0x4033c8, 0x4033d0, 0x4033d8, 0x4033dc, 0x4033e2, 0x4033e4, 0x4033e7,
  0x4033e9, 0x4033ef, 0x4033f6, 0x403400, 0x403403, 0x403409, 0x40340e, 0x403411,
  0x403415, 0x4036a8, 0x4036ab, 0x4036b3, 0x4036b7, 0x4036bb, 0x4036c7, 0x4036d3
]

/-! ## Generic `DeadlinesGateSite` row builder for `f_4011a0` -/

local macro "dl_prep_site " pc:num "," bs:term "," blk:num "," idx:num "," body:term "," depth:num "," st:term "," ex:term : term =>
  `(DeadlinesGateSite.ofModels $pc $bs
      ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, $blk, $idx, ($body Img.place_f_4011a0)⟩
      $st $ex (by kernel_rfl)
      (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
            (by simp [Img.sections]) ($pc - 0x400000) (List.length $bs) <;> decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel)
      (by intro s g; exact dl_lifted_pre g,$depth) (by intro s; rfl))

/-! ## 125 certified non-branch, non-call rows -/

noncomputable def prepRow402bdf : DeadlinesGateSite :=
  dl_prep_site 0x402bdf, [0x48, 0x89, 0xb4, 0x24, 0xc8, 0x0, 0x0, 0x0], 63, 941, Img.Fn.f_4011a0.b63, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_r64_effect_step_data 0x402bdf 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0xc8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_r64_effect_exact_data 0x402bdf 0x48 (by decide +kernel) 6 (.sib 4 none 0 (.d32 0xc8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow402be7 : DeadlinesGateSite :=
  dl_prep_site 0x402be7, [0x4c, 0x8d, 0xb3, 0x40, 0x30, 0x0, 0x0], 63, 942, Img.Fn.f_4011a0.b63, 2,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402be7 0x4c (by decide +kernel) 6 (.base 3 (.d32 0x3040)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402be7 0x4c (by decide +kernel) 6 (.base 3 (.d32 0x3040)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402bee : DeadlinesGateSite :=
  dl_prep_site 0x402bee, [0x48, 0x8d, 0xbb, 0xb5, 0x30, 0x10, 0x0], 63, 943, Img.Fn.f_4011a0.b63, 4,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402bee 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x1030b5)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402bee 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x1030b5)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402bf5 : DeadlinesGateSite :=
  dl_prep_site 0x402bf5, [0xba, 0x1d, 0x36, 0x0, 0x0], 63, 944, Img.Fn.f_4011a0.b63, 6,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x402bf5 0xba (by decide +kernel) 0x361d) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x402bf5 0xba (by decide +kernel) 0x361d) tsc pf))

noncomputable def prepRow402bfa : DeadlinesGateSite :=
  dl_prep_site 0x402bfa, [0x31, 0xf6], 63, 945, Img.Fn.f_4011a0.b63, 8,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x402bfa 0xf6 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x402bfa 0xf6 (by decide +kernel)) tsc pf))

noncomputable def prepRow402c02 : DeadlinesGateSite :=
  dl_prep_site 0x402c02, [0xc7, 0x83, 0xb1, 0x30, 0x10, 0x0, 0x5a, 0x52, 0x33, 0x4e], 64, 947, Img.Fn.f_4011a0.b64, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x402c02 (.base 3 (.d32 0x1030b1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4e33525a)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x402c02 (.base 3 (.d32 0x1030b1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x4e33525a)) tsc pf))

noncomputable def prepRow402c0c : DeadlinesGateSite :=
  dl_prep_site 0x402c0c, [0x4c, 0x8d, 0xbb, 0x50, 0x30, 0x0, 0x0], 64, 948, Img.Fn.f_4011a0.b64, 2,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402c0c 0x4c (by decide +kernel) 7 (.base 3 (.d32 0x3050)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402c0c 0x4c (by decide +kernel) 7 (.base 3 (.d32 0x3050)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c13 : DeadlinesGateSite :=
  dl_prep_site 0x402c13, [0x4c, 0x89, 0xf7], 64, 949, Img.Fn.f_4011a0.b64, 4,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x402c13 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x402c13 0x4c 0xf7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c1b : DeadlinesGateSite :=
  dl_prep_site 0x402c1b, [0x41, 0xb5, 0x1], 65, 951, Img.Fn.f_4011a0.b65, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r8_imm8_rex_effect_step 0x402c1b 0x41 (by decide +kernel) 0xb5 (by decide +kernel) 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r8_imm8_rex_effect_exact 0x402c1b 0x41 (by decide +kernel) 0xb5 (by decide +kernel) 0x1) tsc pf))

noncomputable def prepRow402c1e : DeadlinesGateSite :=
  dl_prep_site 0x402c1e, [0x48, 0x85, 0xc0], 65, 952, Img.Fn.f_4011a0.b65, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x402c1e 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x402c1e 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c27 : DeadlinesGateSite :=
  dl_prep_site 0x402c27, [0x48, 0x8d, 0xbb, 0x48, 0x30, 0x0, 0x0], 66, 954, Img.Fn.f_4011a0.b66, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402c27 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x3048)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402c27 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x3048)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c33 : DeadlinesGateSite :=
  dl_prep_site 0x402c33, [0x48, 0x85, 0xc0], 67, 956, Img.Fn.f_4011a0.b67, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x402c33 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x402c33 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c3c : DeadlinesGateSite :=
  dl_prep_site 0x402c3c, [0x4c, 0x89, 0xff], 68, 958, Img.Fn.f_4011a0.b68, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x402c3c 0x4c 0xff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x402c3c 0x4c 0xff (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c44 : DeadlinesGateSite :=
  dl_prep_site 0x402c44, [0x48, 0x85, 0xc0], 69, 960, Img.Fn.f_4011a0.b69, 1,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x402c44 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x402c44 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c4d : DeadlinesGateSite :=
  dl_prep_site 0x402c4d, [0x4c, 0x8d, 0xa4, 0x24, 0xe0, 0x1, 0x0, 0x0], 70, 962, Img.Fn.f_4011a0.b70, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402c4d 0x4c (by decide +kernel) 4 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402c4d 0x4c (by decide +kernel) 4 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c55 : DeadlinesGateSite :=
  dl_prep_site 0x402c55, [0x45, 0x31, 0xed], 70, 963, Img.Fn.f_4011a0.b70, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x402c55 0x45 0xed (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x402c55 0x45 0xed (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c58 : DeadlinesGateSite :=
  dl_prep_site 0x402c58, [0xba, 0xfe, 0x3, 0x0, 0x0], 70, 964, Img.Fn.f_4011a0.b70, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x402c58 0xba (by decide +kernel) 0x3fe) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x402c58 0xba (by decide +kernel) 0x3fe) tsc pf))

noncomputable def prepRow402c5d : DeadlinesGateSite :=
  dl_prep_site 0x402c5d, [0x4c, 0x89, 0xe7], 70, 965, Img.Fn.f_4011a0.b70, 7,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x402c5d 0x4c 0xe7 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x402c5d 0x4c 0xe7 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c60 : DeadlinesGateSite :=
  dl_prep_site 0x402c60, [0x31, 0xf6], 70, 966, Img.Fn.f_4011a0.b70, 9,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x402c60 0xf6 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x402c60 0xf6 (by decide +kernel)) tsc pf))

noncomputable def prepRow402c68 : DeadlinesGateSite :=
  dl_prep_site 0x402c68, [0xf, 0xb7, 0x93, 0x88, 0x30, 0x0, 0x0], 71, 968, Img.Fn.f_4011a0.b71, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m16_effect_step_data 0x402c68 2 (.base 3 (.d32 0x3088)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m16_effect_exact_data 0x402c68 2 (.base 3 (.d32 0x3088)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow402c6f : DeadlinesGateSite :=
  dl_prep_site 0x402c6f, [0x89, 0xd6], 71, 969, Img.Fn.f_4011a0.b71, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step 0x402c6f 0xd6 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact 0x402c6f 0xd6 (by decide +kernel)) tsc pf))

noncomputable def prepRow402c71 : DeadlinesGateSite :=
  dl_prep_site 0x402c71, [0x66, 0xc1, 0xc6, 0x8], 71, 970, Img.Fn.f_4011a0.b71, 5,
    (fun tsc pf => (StepEffectAt.of_model (rol_r16_imm8_effect_step 0x402c71 0xc6 0x8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (rol_r16_imm8_effect_exact 0x402c71 0xc6 0x8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c75 : DeadlinesGateSite :=
  dl_prep_site 0x402c75, [0xf, 0xb7, 0xc6], 71, 971, Img.Fn.f_4011a0.b71, 7,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step 0x402c75 0xc6 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact 0x402c75 0xc6 (by decide +kernel)) tsc pf))

noncomputable def prepRow402c78 : DeadlinesGateSite :=
  dl_prep_site 0x402c78, [0x3d, 0xfe, 0x1, 0x0, 0x0], 71, 972, Img.Fn.f_4011a0.b71, 9,
    (fun tsc pf => (StepEffectAt.of_model (cmp_eax_imm32_effect_step 0x402c78 0x1fe) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_eax_imm32_effect_exact 0x402c78 0x1fe) tsc pf))

noncomputable def prepRow402c7d : DeadlinesGateSite :=
  dl_prep_site 0x402c7d, [0xb8, 0xfe, 0x1, 0x0, 0x0], 71, 973, Img.Fn.f_4011a0.b71, 11,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x402c7d 0xb8 (by decide +kernel) 0x1fe) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x402c7d 0xb8 (by decide +kernel) 0x1fe) tsc pf))

noncomputable def prepRow402c82 : DeadlinesGateSite :=
  dl_prep_site 0x402c82, [0xb9, 0xfe, 0x1, 0x0, 0x0], 71, 974, Img.Fn.f_4011a0.b71, 13,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x402c82 0xb9 (by decide +kernel) 0x1fe) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x402c82 0xb9 (by decide +kernel) 0x1fe) tsc pf))

noncomputable def prepRow402c87 : DeadlinesGateSite :=
  dl_prep_site 0x402c87, [0xf, 0x42, 0xce], 71, 975, Img.Fn.f_4011a0.b71, 15,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x402c87 2 0xce (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x402c87 2 0xce (by decide +kernel) c)) tsc pf))

noncomputable def prepRow402c8a : DeadlinesGateSite :=
  dl_prep_site 0x402c8a, [0x66, 0x85, 0xd2], 71, 976, Img.Fn.f_4011a0.b71, 17,
    (fun tsc pf => (StepEffectAt.of_model (test_r16_r16_effect_step 0x402c8a 0xd2 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r16_r16_effect_exact 0x402c8a 0xd2 (by decide +kernel)) tsc pf))

noncomputable def prepRow402c93 : DeadlinesGateSite :=
  dl_prep_site 0x402c93, [0xf, 0xb7, 0xc9], 72, 978, Img.Fn.f_4011a0.b72, 1,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step 0x402c93 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact 0x402c93 0xc9 (by decide +kernel)) tsc pf))

noncomputable def prepRow402c96 : DeadlinesGateSite :=
  dl_prep_site 0x402c96, [0x48, 0x8d, 0x93, 0x8a, 0x30, 0x0, 0x0], 72, 979, Img.Fn.f_4011a0.b72, 3,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402c96 0x48 (by decide +kernel) 2 (.base 3 (.d32 0x308a)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402c96 0x48 (by decide +kernel) 2 (.base 3 (.d32 0x308a)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402c9d : DeadlinesGateSite :=
  dl_prep_site 0x402c9d, [0x48, 0x8d, 0x34, 0xb], 72, 980, Img.Fn.f_4011a0.b72, 5,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402c9d 0x48 (by decide +kernel) 6 (.sib 3 (some 1) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402c9d 0x48 (by decide +kernel) 6 (.sib 3 (some 1) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402ca1 : DeadlinesGateSite :=
  dl_prep_site 0x402ca1, [0x48, 0x81, 0xc6, 0x8a, 0x30, 0x0, 0x0], 72, 981, Img.Fn.f_4011a0.b72, 7,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm32_effect_step 0x402ca1 0x48 0xc6 0x308a (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm32_effect_exact 0x402ca1 0x48 0xc6 0x308a (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402ca8 : DeadlinesGateSite :=
  dl_prep_site 0x402ca8, [0x31, 0xc9], 72, 982, Img.Fn.f_4011a0.b72, 9,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x402ca8 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x402ca8 0xc9 (by decide +kernel)) tsc pf))

noncomputable def prepRow402caa : DeadlinesGateSite :=
  dl_prep_site 0x402caa, [0xbf, 0x20, 0x0, 0x0, 0x0], 72, 983, Img.Fn.f_4011a0.b72, 11,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x402caa 0xbf (by decide +kernel) 0x20) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x402caa 0xbf (by decide +kernel) 0x20) tsc pf))

noncomputable def prepRow402caf : DeadlinesGateSite :=
  dl_prep_site 0x402caf, [0x90], 72, 984, Img.Fn.f_4011a0.b72, 12,
    (fun tsc pf => (StepEffectAt.of_model (nop_effect_step 0x402caf) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_effect_exact 0x402caf) tsc pf))

noncomputable def prepRow402cb0 : DeadlinesGateSite :=
  dl_prep_site 0x402cb0, [0x48, 0x81, 0xf9, 0xfe, 0x3, 0x0, 0x0], 73, 985, Img.Fn.f_4011a0.b73, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x402cb0 0x48 0xf9 0x3fe (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x402cb0 0x48 0xf9 0x3fe (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cbd : DeadlinesGateSite :=
  dl_prep_site 0x402cbd, [0x4c, 0x8d, 0x4, 0xa], 74, 987, Img.Fn.f_4011a0.b74, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x402cbd 0x4c (by decide +kernel) 0 (.sib 2 (some 1) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x402cbd 0x4c (by decide +kernel) 0 (.sib 2 (some 1) 0 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cc1 : DeadlinesGateSite :=
  dl_prep_site 0x402cc1, [0x45, 0xf, 0xb6, 0x8], 74, 988, Img.Fn.f_4011a0.b74, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_rex_effect_step_data 0x402cc1 0x45 (by decide +kernel) 1 (.base 8 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_rex_effect_exact_data 0x402cc1 0x45 (by decide +kernel) 1 (.base 8 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow402cc5 : DeadlinesGateSite :=
  dl_prep_site 0x402cc5, [0x45, 0x89, 0xca], 74, 989, Img.Fn.f_4011a0.b74, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x402cc5 0x45 0xca (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x402cc5 0x45 0xca (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cc8 : DeadlinesGateSite :=
  dl_prep_site 0x402cc8, [0x41, 0x80, 0xf9, 0xa], 74, 990, Img.Fn.f_4011a0.b74, 7,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_imm8_rex_effect_step 0x402cc8 0x41 0xf9 0xa (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_imm8_rex_effect_exact 0x402cc8 0x41 0xf9 0xa (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402ccc : DeadlinesGateSite :=
  dl_prep_site 0x402ccc, [0x44, 0xf, 0x44, 0xcf], 74, 991, Img.Fn.f_4011a0.b74, 9,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x402ccc 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x402ccc 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf))

noncomputable def prepRow402cd0 : DeadlinesGateSite :=
  dl_prep_site 0x402cd0, [0x45, 0x84, 0xd2], 74, 992, Img.Fn.f_4011a0.b74, 11,
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_rex_effect_step 0x402cd0 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_rex_effect_exact 0x402cd0 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cd3 : DeadlinesGateSite :=
  dl_prep_site 0x402cd3, [0x44, 0xf, 0x44, 0xcf], 74, 993, Img.Fn.f_4011a0.b74, 13,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x402cd3 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x402cd3 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf))

noncomputable def prepRow402cd7 : DeadlinesGateSite :=
  dl_prep_site 0x402cd7, [0x44, 0x88, 0x8c, 0xc, 0xe0, 0x1, 0x0, 0x0], 74, 994, Img.Fn.f_4011a0.b74, 14,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_r8_rex_effect_step_data 0x402cd7 0x44 (by decide +kernel) 1 (.sib 4 (some 1) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_r8_rex_effect_exact_data 0x402cd7 0x44 (by decide +kernel) 1 (.sib 4 (some 1) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow402cdf : DeadlinesGateSite :=
  dl_prep_site 0x402cdf, [0x49, 0xff, 0xc0], 74, 995, Img.Fn.f_4011a0.b74, 16,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x402cdf 0x49 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x402cdf 0x49 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402ce2 : DeadlinesGateSite :=
  dl_prep_site 0x402ce2, [0x49, 0x39, 0xf0], 74, 996, Img.Fn.f_4011a0.b74, 18,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x402ce2 0x49 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x402ce2 0x49 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402ceb : DeadlinesGateSite :=
  dl_prep_site 0x402ceb, [0x45, 0xf, 0xb6, 0x8], 75, 998, Img.Fn.f_4011a0.b75, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_rex_effect_step_data 0x402ceb 0x45 (by decide +kernel) 1 (.base 8 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_rex_effect_exact_data 0x402ceb 0x45 (by decide +kernel) 1 (.base 8 .none) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow402cef : DeadlinesGateSite :=
  dl_prep_site 0x402cef, [0x45, 0x89, 0xca], 75, 999, Img.Fn.f_4011a0.b75, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x402cef 0x45 0xca (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x402cef 0x45 0xca (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cf2 : DeadlinesGateSite :=
  dl_prep_site 0x402cf2, [0x41, 0x80, 0xf9, 0xa], 75, 1000, Img.Fn.f_4011a0.b75, 5,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_imm8_rex_effect_step 0x402cf2 0x41 0xf9 0xa (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_imm8_rex_effect_exact 0x402cf2 0x41 0xf9 0xa (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cf6 : DeadlinesGateSite :=
  dl_prep_site 0x402cf6, [0x44, 0xf, 0x44, 0xcf], 75, 1001, Img.Fn.f_4011a0.b75, 7,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x402cf6 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x402cf6 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf))

noncomputable def prepRow402cfa : DeadlinesGateSite :=
  dl_prep_site 0x402cfa, [0x45, 0x84, 0xd2], 75, 1002, Img.Fn.f_4011a0.b75, 9,
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_rex_effect_step 0x402cfa 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_rex_effect_exact 0x402cfa 0x45 0xd2 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402cfd : DeadlinesGateSite :=
  dl_prep_site 0x402cfd, [0x44, 0xf, 0x44, 0xcf], 75, 1003, Img.Fn.f_4011a0.b75, 11,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x402cfd 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x402cfd 4 0x44 (by decide +kernel) 0xcf (by decide +kernel) c)) tsc pf))

noncomputable def prepRow402d01 : DeadlinesGateSite :=
  dl_prep_site 0x402d01, [0x44, 0x88, 0x8c, 0xc, 0xe1, 0x1, 0x0, 0x0], 75, 1004, Img.Fn.f_4011a0.b75, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_r8_rex_effect_step_data 0x402d01 0x44 (by decide +kernel) 1 (.sib 4 (some 1) 0 (.d32 0x1e1)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_r8_rex_effect_exact_data 0x402d01 0x44 (by decide +kernel) 1 (.sib 4 (some 1) 0 (.d32 0x1e1)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow402d09 : DeadlinesGateSite :=
  dl_prep_site 0x402d09, [0x48, 0x83, 0xc1, 0x2], 75, 1005, Img.Fn.f_4011a0.b75, 14,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x402d09 0x48 0xc1 0x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x402d09 0x48 0xc1 0x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402d0d : DeadlinesGateSite :=
  dl_prep_site 0x402d0d, [0x49, 0xff, 0xc0], 75, 1006, Img.Fn.f_4011a0.b75, 16,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x402d0d 0x49 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x402d0d 0x49 0xc0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402d10 : DeadlinesGateSite :=
  dl_prep_site 0x402d10, [0x49, 0x39, 0xf0], 75, 1007, Img.Fn.f_4011a0.b75, 18,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x402d10 0x49 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x402d10 0x49 0xf0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402d15 : DeadlinesGateSite :=
  dl_prep_site 0x402d15, [0x49, 0x89, 0xcd], 76, 1009, Img.Fn.f_4011a0.b76, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x402d15 0x49 0xcd (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x402d15 0x49 0xcd (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow402d18 : DeadlinesGateSite :=
  dl_prep_site 0x402d18, [0x48, 0xff, 0xc9], 76, 1010, Img.Fn.f_4011a0.b76, 3,
    (fun tsc pf => (StepEffectAt.of_model (dec_r64_effect_step 0x402d18 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (dec_r64_effect_exact 0x402d18 0x48 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4032c7 : DeadlinesGateSite :=
  dl_prep_site 0x4032c7, [0x4c, 0x8d, 0x69, 0x1], 137, 1247, Img.Fn.f_4011a0.b137, 1,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x4032c7 0x4c (by decide +kernel) 5 (.base 1 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x4032c7 0x4c (by decide +kernel) 5 (.base 1 (.d8 0x1)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4032cb : DeadlinesGateSite :=
  dl_prep_site 0x4032cb, [0x48, 0x81, 0xf9, 0xfd, 0x3, 0x0, 0x0], 138, 1248, Img.Fn.f_4011a0.b138, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x4032cb 0x48 0xf9 0x3fd (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x4032cb 0x48 0xf9 0x3fd (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4032d8 : DeadlinesGateSite :=
  dl_prep_site 0x4032d8, [0x42, 0xc6, 0x84, 0x2c, 0xe0, 0x1, 0x0, 0x0, 0xa], 139, 1250, Img.Fn.f_4011a0.b139, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_rex_effect_step_data 0x4032d8 0x42 (by decide +kernel) (.sib 4 (some 13) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xa)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_rex_effect_exact_data 0x4032d8 0x42 (by decide +kernel) (.sib 4 (some 13) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xa)) tsc pf))

noncomputable def prepRow4032e1 : DeadlinesGateSite :=
  dl_prep_site 0x4032e1, [0x49, 0xff, 0xc5], 139, 1251, Img.Fn.f_4011a0.b139, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x4032e1 0x49 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x4032e1 0x49 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4032e4 : DeadlinesGateSite :=
  dl_prep_site 0x4032e4, [0xf, 0xb7, 0x8b, 0x88, 0x32, 0x0, 0x0], 139, 1252, Img.Fn.f_4011a0.b139, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m16_effect_step_data 0x4032e4 1 (.base 3 (.d32 0x3288)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m16_effect_exact_data 0x4032e4 1 (.base 3 (.d32 0x3288)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow4032eb : DeadlinesGateSite :=
  dl_prep_site 0x4032eb, [0x89, 0xca], 139, 1253, Img.Fn.f_4011a0.b139, 6,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step 0x4032eb 0xca (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact 0x4032eb 0xca (by decide +kernel)) tsc pf))

noncomputable def prepRow4032ed : DeadlinesGateSite :=
  dl_prep_site 0x4032ed, [0x66, 0xc1, 0xc2, 0x8], 139, 1254, Img.Fn.f_4011a0.b139, 8,
    (fun tsc pf => (StepEffectAt.of_model (rol_r16_imm8_effect_step 0x4032ed 0xc2 0x8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (rol_r16_imm8_effect_exact 0x4032ed 0xc2 0x8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4032f1 : DeadlinesGateSite :=
  dl_prep_site 0x4032f1, [0xf, 0xb7, 0xf2], 139, 1255, Img.Fn.f_4011a0.b139, 10,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step 0x4032f1 0xf2 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact 0x4032f1 0xf2 (by decide +kernel)) tsc pf))

noncomputable def prepRow4032f4 : DeadlinesGateSite :=
  dl_prep_site 0x4032f4, [0x81, 0xfe, 0xfe, 0x1, 0x0, 0x0], 139, 1256, Img.Fn.f_4011a0.b139, 12,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r32_imm32_effect_step 0x4032f4 0xfe 0x1fe (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r32_imm32_effect_exact 0x4032f4 0xfe 0x1fe (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4032fa : DeadlinesGateSite :=
  dl_prep_site 0x4032fa, [0xf, 0x42, 0xc2], 139, 1257, Img.Fn.f_4011a0.b139, 14,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x4032fa 2 0xc2 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x4032fa 2 0xc2 (by decide +kernel) c)) tsc pf))

noncomputable def prepRow4032fd : DeadlinesGateSite :=
  dl_prep_site 0x4032fd, [0x66, 0x85, 0xc9], 139, 1258, Img.Fn.f_4011a0.b139, 16,
    (fun tsc pf => (StepEffectAt.of_model (test_r16_r16_effect_step 0x4032fd 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r16_r16_effect_exact 0x4032fd 0xc9 (by decide +kernel)) tsc pf))

noncomputable def prepRow403302 : DeadlinesGateSite :=
  dl_prep_site 0x403302, [0xf, 0xb7, 0xc0], 140, 1260, Img.Fn.f_4011a0.b140, 1,
    (fun tsc pf => (StepEffectAt.of_model (movzx_r32_r16_effect_step 0x403302 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (movzx_r32_r16_effect_exact 0x403302 0xc0 (by decide +kernel)) tsc pf))

noncomputable def prepRow403305 : DeadlinesGateSite :=
  dl_prep_site 0x403305, [0x31, 0xc9], 140, 1261, Img.Fn.f_4011a0.b140, 3,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x403305 0xc9 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x403305 0xc9 (by decide +kernel)) tsc pf))

noncomputable def prepRow403307 : DeadlinesGateSite :=
  dl_prep_site 0x403307, [0xba, 0x20, 0x0, 0x0, 0x0], 140, 1262, Img.Fn.f_4011a0.b140, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_imm32_effect_step 0x403307 0xba (by decide +kernel) 0x20) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_imm32_effect_exact 0x403307 0xba (by decide +kernel) 0x20) tsc pf))

noncomputable def prepRow40330c : DeadlinesGateSite :=
  dl_prep_site 0x40330c, [0xf, 0x1f, 0x40, 0x0], 140, 1263, Img.Fn.f_4011a0.b140, 6,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x40330c [] (by decide +kernel) (by decide +kernel) (.base 0 (.d8 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x40330c [] (by decide +kernel) (by decide +kernel) (.base 0 (.d8 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403310 : DeadlinesGateSite :=
  dl_prep_site 0x403310, [0x49, 0x81, 0xfd, 0xfe, 0x3, 0x0, 0x0], 141, 1264, Img.Fn.f_4011a0.b141, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x403310 0x49 0xfd 0x3fe (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x403310 0x49 0xfd 0x3fe (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40331d : DeadlinesGateSite :=
  dl_prep_site 0x40331d, [0xf, 0xb6, 0xb4, 0xb, 0x8a, 0x32, 0x0, 0x0], 142, 1266, Img.Fn.f_4011a0.b142, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movzx_r32_m8_effect_step_data 0x40331d 6 (.sib 3 (some 1) 0 (.d32 0x328a)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movzx_r32_m8_effect_exact_data 0x40331d 6 (.sib 3 (some 1) 0 (.d32 0x328a)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow403325 : DeadlinesGateSite :=
  dl_prep_site 0x403325, [0x89, 0xf7], 142, 1267, Img.Fn.f_4011a0.b142, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r32_r32_effect_step 0x403325 0xf7 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r32_r32_effect_exact 0x403325 0xf7 (by decide +kernel)) tsc pf))

noncomputable def prepRow403327 : DeadlinesGateSite :=
  dl_prep_site 0x403327, [0x40, 0x80, 0xfe, 0xa], 142, 1268, Img.Fn.f_4011a0.b142, 5,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r8_imm8_rex_effect_step 0x403327 0x40 0xfe 0xa (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r8_imm8_rex_effect_exact 0x403327 0x40 0xfe 0xa (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40332b : DeadlinesGateSite :=
  dl_prep_site 0x40332b, [0xf, 0x44, 0xf2], 142, 1269, Img.Fn.f_4011a0.b142, 7,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x40332b 4 0xf2 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x40332b 4 0xf2 (by decide +kernel) c)) tsc pf))

noncomputable def prepRow40332e : DeadlinesGateSite :=
  dl_prep_site 0x40332e, [0x40, 0x84, 0xff], 142, 1270, Img.Fn.f_4011a0.b142, 9,
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_rex_effect_step 0x40332e 0x40 0xff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_rex_effect_exact 0x40332e 0x40 0xff (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403331 : DeadlinesGateSite :=
  dl_prep_site 0x403331, [0xf, 0x44, 0xf2], 142, 1271, Img.Fn.f_4011a0.b142, 11,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (cmov_r32_r32_effect_step 0x403331 4 0xf2 (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (cmov_r32_r32_effect_exact 0x403331 4 0xf2 (by decide +kernel) c)) tsc pf))

noncomputable def prepRow403334 : DeadlinesGateSite :=
  dl_prep_site 0x403334, [0x42, 0x88, 0xb4, 0x2c, 0xe0, 0x1, 0x0, 0x0], 142, 1272, Img.Fn.f_4011a0.b142, 12,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_r8_rex_effect_step_data 0x403334 0x42 (by decide +kernel) 6 (.sib 4 (some 13) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_r8_rex_effect_exact_data 0x403334 0x42 (by decide +kernel) 6 (.sib 4 (some 13) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow40333c : DeadlinesGateSite :=
  dl_prep_site 0x40333c, [0x49, 0xff, 0xc5], 142, 1273, Img.Fn.f_4011a0.b142, 14,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x40333c 0x49 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x40333c 0x49 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40333f : DeadlinesGateSite :=
  dl_prep_site 0x40333f, [0x48, 0xff, 0xc1], 142, 1274, Img.Fn.f_4011a0.b142, 16,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x40333f 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x40333f 0x48 0xc1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403342 : DeadlinesGateSite :=
  dl_prep_site 0x403342, [0x48, 0x39, 0xc8], 142, 1275, Img.Fn.f_4011a0.b142, 18,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x403342 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x403342 0x48 0xc8 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403347 : DeadlinesGateSite :=
  dl_prep_site 0x403347, [0x49, 0x81, 0xfd, 0xfe, 0x3, 0x0, 0x0], 143, 1277, Img.Fn.f_4011a0.b143, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm32_effect_step 0x403347 0x49 0xfd 0x3fe (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm32_effect_exact 0x403347 0x49 0xfd 0x3fe (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403354 : DeadlinesGateSite :=
  dl_prep_site 0x403354, [0x42, 0xc6, 0x84, 0x2c, 0xe0, 0x1, 0x0, 0x0, 0xa], 144, 1279, Img.Fn.f_4011a0.b144, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_rex_effect_step_data 0x403354 0x42 (by decide +kernel) (.sib 4 (some 13) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xa)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_rex_effect_exact_data 0x403354 0x42 (by decide +kernel) (.sib 4 (some 13) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xa)) tsc pf))

noncomputable def prepRow40335d : DeadlinesGateSite :=
  dl_prep_site 0x40335d, [0x49, 0xff, 0xc5], 144, 1280, Img.Fn.f_4011a0.b144, 2,
    (fun tsc pf => (StepEffectAt.of_model (inc_r64_effect_step 0x40335d 0x49 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (inc_r64_effect_exact 0x40335d 0x49 0xc5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403360 : DeadlinesGateSite :=
  dl_prep_site 0x403360, [0x48, 0x63, 0xab, 0x44, 0x30, 0x0, 0x0], 144, 1281, Img.Fn.f_4011a0.b144, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x403360 0x48 (by decide +kernel) 5 (.base 3 (.d32 0x3044)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data 0x403360 0x48 (by decide +kernel) 5 (.base 3 (.d32 0x3044)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow403367 : DeadlinesGateSite :=
  dl_prep_site 0x403367, [0x66, 0xf, 0x1f, 0x84, 0x0, 0x0, 0x0, 0x0, 0x0], 144, 1282, Img.Fn.f_4011a0.b144, 5,
    (fun tsc pf => (StepEffectAt.of_model (nop_m_effect_step 0x403367 [0x66] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_m_effect_exact 0x403367 [0x66] (by decide +kernel) (by decide +kernel) (.sib 0 (some 0) 0 (.d32 0x0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403370 : DeadlinesGateSite :=
  dl_prep_site 0x403370, [0x48, 0x89, 0xef], 145, 1283, Img.Fn.f_4011a0.b145, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x403370 0x48 0xef (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x403370 0x48 0xef (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403373 : DeadlinesGateSite :=
  dl_prep_site 0x403373, [0x4c, 0x89, 0xe6], 145, 1284, Img.Fn.f_4011a0.b145, 3,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x403373 0x4c 0xe6 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x403373 0x4c 0xe6 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403376 : DeadlinesGateSite :=
  dl_prep_site 0x403376, [0x4c, 0x89, 0xea], 145, 1285, Img.Fn.f_4011a0.b145, 5,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x403376 0x4c 0xea (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x403376 0x4c 0xea (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40337e : DeadlinesGateSite :=
  dl_prep_site 0x40337e, [0x48, 0x83, 0xf8, 0xfc], 146, 1287, Img.Fn.f_4011a0.b146, 1,
    (fun tsc pf => (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x40337e 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x40337e 0x48 0xf8 0xfc (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403384 : DeadlinesGateSite :=
  dl_prep_site 0x403384, [0x48, 0x85, 0xc0], 147, 1289, Img.Fn.f_4011a0.b147, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x403384 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x403384 0x48 0xc0 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403387 : DeadlinesGateSite :=
  dl_prep_site 0x403387, [0xf, 0x9e, 0xc2], 147, 1290, Img.Fn.f_4011a0.b147, 5,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x403387 14 0xc2 (by decide +kernel) (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x403387 14 0xc2 (by decide +kernel) (by decide +kernel) c)) tsc pf))

noncomputable def prepRow40338a : DeadlinesGateSite :=
  dl_prep_site 0x40338a, [0x49, 0x29, 0xc5], 147, 1291, Img.Fn.f_4011a0.b147, 8,
    (fun tsc pf => (StepEffectAt.of_model (sub_r64_r64_effect_step 0x40338a 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (sub_r64_r64_effect_exact 0x40338a 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40338d : DeadlinesGateSite :=
  dl_prep_site 0x40338d, [0xf, 0x92, 0xc1], 147, 1292, Img.Fn.f_4011a0.b147, 10,
    (fun tsc pf => (StepEffectAt.of_model (StepEffect.atFlags fun c => (setcc_r8_effect_step 0x40338d 2 0xc1 (by decide +kernel) (by decide +kernel) c)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (StepExact.atFlags fun c => (setcc_r8_effect_exact 0x40338d 2 0xc1 (by decide +kernel) (by decide +kernel) c)) tsc pf))

noncomputable def prepRow403390 : DeadlinesGateSite :=
  dl_prep_site 0x403390, [0x8, 0xd1], 147, 1293, Img.Fn.f_4011a0.b147, 13,
    (fun tsc pf => (StepEffectAt.of_model (or_r8_r8_effect_step 0x403390 0xd1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (or_r8_r8_effect_exact 0x403390 0xd1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403394 : DeadlinesGateSite :=
  dl_prep_site 0x403394, [0x49, 0x1, 0xc4], 148, 1295, Img.Fn.f_4011a0.b148, 1,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_r64_effect_step 0x403394 0x49 0xc4 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_r64_effect_exact 0x403394 0x49 0xc4 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403397 : DeadlinesGateSite :=
  dl_prep_site 0x403397, [0x4d, 0x85, 0xed], 148, 1296, Img.Fn.f_4011a0.b148, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x403397 0x4d 0xed (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x403397 0x4d 0xed (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40339c : DeadlinesGateSite :=
  dl_prep_site 0x40339c, [0x31, 0xc0], 149, 1298, Img.Fn.f_4011a0.b149, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_effect_step 0x40339c 0xc0 (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_effect_exact 0x40339c 0xc0 (by decide +kernel)) tsc pf))

noncomputable def prepRow40339e : DeadlinesGateSite :=
  dl_prep_site 0x40339e, [0x66, 0x90], 149, 1299, Img.Fn.f_4011a0.b149, 2,
    (fun tsc pf => (StepEffectAt.of_model (nop_66_effect_step 0x40339e) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (nop_66_effect_exact 0x40339e) tsc pf))

noncomputable def prepRow4033a0 : DeadlinesGateSite :=
  dl_prep_site 0x4033a0, [0xc6, 0x84, 0x4, 0xe0, 0x1, 0x0, 0x0, 0x0], 150, 1300, Img.Fn.f_4011a0.b150, 0,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033a0 (.sib 4 (some 0) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033a0 (.sib 4 (some 0) 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033a8 : DeadlinesGateSite :=
  dl_prep_site 0x4033a8, [0xc6, 0x84, 0x4, 0xe1, 0x1, 0x0, 0x0, 0x0], 150, 1301, Img.Fn.f_4011a0.b150, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033a8 (.sib 4 (some 0) 0 (.d32 0x1e1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033a8 (.sib 4 (some 0) 0 (.d32 0x1e1)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033b0 : DeadlinesGateSite :=
  dl_prep_site 0x4033b0, [0xc6, 0x84, 0x4, 0xe2, 0x1, 0x0, 0x0, 0x0], 150, 1302, Img.Fn.f_4011a0.b150, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033b0 (.sib 4 (some 0) 0 (.d32 0x1e2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033b0 (.sib 4 (some 0) 0 (.d32 0x1e2)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033b8 : DeadlinesGateSite :=
  dl_prep_site 0x4033b8, [0xc6, 0x84, 0x4, 0xe3, 0x1, 0x0, 0x0, 0x0], 150, 1303, Img.Fn.f_4011a0.b150, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033b8 (.sib 4 (some 0) 0 (.d32 0x1e3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033b8 (.sib 4 (some 0) 0 (.d32 0x1e3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033c0 : DeadlinesGateSite :=
  dl_prep_site 0x4033c0, [0xc6, 0x84, 0x4, 0xe4, 0x1, 0x0, 0x0, 0x0], 150, 1304, Img.Fn.f_4011a0.b150, 4,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033c0 (.sib 4 (some 0) 0 (.d32 0x1e4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033c0 (.sib 4 (some 0) 0 (.d32 0x1e4)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033c8 : DeadlinesGateSite :=
  dl_prep_site 0x4033c8, [0xc6, 0x84, 0x4, 0xe5, 0x1, 0x0, 0x0, 0x0], 150, 1305, Img.Fn.f_4011a0.b150, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033c8 (.sib 4 (some 0) 0 (.d32 0x1e5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033c8 (.sib 4 (some 0) 0 (.d32 0x1e5)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033d0 : DeadlinesGateSite :=
  dl_prep_site 0x4033d0, [0xc6, 0x84, 0x4, 0xe6, 0x1, 0x0, 0x0, 0x0], 150, 1306, Img.Fn.f_4011a0.b150, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m8_imm8_effect_step_data 0x4033d0 (.sib 4 (some 0) 0 (.d32 0x1e6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m8_imm8_effect_exact_data 0x4033d0 (.sib 4 (some 0) 0 (.d32 0x1e6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4033d8 : DeadlinesGateSite :=
  dl_prep_site 0x4033d8, [0x48, 0x83, 0xc0, 0x7], 150, 1307, Img.Fn.f_4011a0.b150, 8,
    (fun tsc pf => (StepEffectAt.of_model (add_r64_imm8_effect_step 0x4033d8 0x48 0xc0 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (add_r64_imm8_effect_exact 0x4033d8 0x48 0xc0 0x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4033dc : DeadlinesGateSite :=
  dl_prep_site 0x4033dc, [0x48, 0x3d, 0xfe, 0x3, 0x0, 0x0], 150, 1308, Img.Fn.f_4011a0.b150, 10,
    (fun tsc pf => (StepEffectAt.of_model (cmp_rax_imm32_effect_step 0x4033dc 0x48 0x3fe (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (cmp_rax_imm32_effect_exact 0x4033dc 0x48 0x3fe (by decide +kernel)) tsc pf))

noncomputable def prepRow4033e4 : DeadlinesGateSite :=
  dl_prep_site 0x4033e4, [0x41, 0xb5, 0x1], 151, 1310, Img.Fn.f_4011a0.b151, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r8_imm8_rex_effect_step 0x4033e4 0x41 (by decide +kernel) 0xb5 (by decide +kernel) 0x1) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r8_imm8_rex_effect_exact 0x4033e4 0x41 (by decide +kernel) 0xb5 (by decide +kernel) 0x1) tsc pf))

noncomputable def prepRow4033e7 : DeadlinesGateSite :=
  dl_prep_site 0x4033e7, [0x84, 0xc9], 151, 1311, Img.Fn.f_4011a0.b151, 3,
    (fun tsc pf => (StepEffectAt.of_model (test_r8_r8_effect_step 0x4033e7 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r8_r8_effect_exact 0x4033e7 0xc9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4033ef : DeadlinesGateSite :=
  dl_prep_site 0x4033ef, [0x48, 0x63, 0xbb, 0x44, 0x30, 0x0, 0x0], 152, 1313, Img.Fn.f_4011a0.b152, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (movsxd_r64_m32_effect_step_data 0x4033ef 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x3044)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (movsxd_r64_m32_effect_exact_data 0x4033ef 0x48 (by decide +kernel) 7 (.base 3 (.d32 0x3044)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow4033f6 : DeadlinesGateSite :=
  dl_prep_site 0x4033f6, [0xc7, 0x83, 0x44, 0x30, 0x0, 0x0, 0xff, 0xff, 0xff, 0xff], 152, 1314, Img.Fn.f_4011a0.b152, 2,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m32_imm32_effect_step_data 0x4033f6 (.base 3 (.d32 0x3044)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m32_imm32_effect_exact_data 0x4033f6 (.base 3 (.d32 0x3044)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0xffffffff)) tsc pf))

noncomputable def prepRow403400 : DeadlinesGateSite :=
  dl_prep_site 0x403400, [0x48, 0x85, 0xff], 152, 1315, Img.Fn.f_4011a0.b152, 4,
    (fun tsc pf => (StepEffectAt.of_model (test_r64_r64_effect_step 0x403400 0x48 0xff (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (test_r64_r64_effect_exact 0x403400 0x48 0xff (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow40340e : DeadlinesGateSite :=
  dl_prep_site 0x40340e, [0x49, 0x89, 0xc5], 154, 1318, Img.Fn.f_4011a0.b154, 1,
    (fun tsc pf => (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40340e 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40340e 0x49 0xc5 (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow403411 : DeadlinesGateSite :=
  dl_prep_site 0x403411, [0x49, 0xc1, 0xed, 0x3f], 154, 1319, Img.Fn.f_4011a0.b154, 3,
    (fun tsc pf => (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x403411 0x49 0xed 0x3f (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x403411 0x49 0xed 0x3f (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4036a8 : DeadlinesGateSite :=
  dl_prep_site 0x4036a8, [0x45, 0x31, 0xed], 161, 1416, Img.Fn.f_4011a0.b161, 1,
    (fun tsc pf => (StepEffectAt.of_model (xor_r32_r32_rex_effect_step 0x4036a8 0x45 0xed (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (xor_r32_r32_rex_effect_exact 0x4036a8 0x45 0xed (by decide +kernel) (by decide +kernel)) tsc pf))

noncomputable def prepRow4036ab : DeadlinesGateSite :=
  dl_prep_site 0x4036ab, [0x48, 0x8b, 0x84, 0x24, 0xc8, 0x0, 0x0, 0x0], 162, 1417, Img.Fn.f_4011a0.b162, 1,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x4036ab 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0xc8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x4036ab 0x48 (by decide +kernel) 0 (.sib 4 none 0 (.d32 0xc8)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow4036b3 : DeadlinesGateSite :=
  dl_prep_site 0x4036b3, [0x4c, 0x8b, 0x78, 0x28], 162, 1418, Img.Fn.f_4011a0.b162, 3,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x4036b3 0x4c (by decide +kernel) 7 (.base 0 (.d8 0x28)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x4036b3 0x4c (by decide +kernel) 7 (.base 0 (.d8 0x28)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow4036b7 : DeadlinesGateSite :=
  dl_prep_site 0x4036b7, [0x48, 0x8b, 0x68, 0x30], 162, 1419, Img.Fn.f_4011a0.b162, 5,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_r64_m64_effect_step_data 0x4036b7 0x48 (by decide +kernel) 5 (.base 0 (.d8 0x30)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_r64_m64_effect_exact_data 0x4036b7 0x48 (by decide +kernel) 5 (.base 0 (.d8 0x30)) (by decide +kernel) (by decide +kernel) (by decide +kernel))) tsc pf))

noncomputable def prepRow4036bb : DeadlinesGateSite :=
  dl_prep_site 0x4036bb, [0x48, 0xc7, 0x84, 0x24, 0xe8, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], 162, 1420, Img.Fn.f_4011a0.b162, 6,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4036bb 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x1e8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4036bb 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x1e8)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4036c7 : DeadlinesGateSite :=
  dl_prep_site 0x4036c7, [0x48, 0xc7, 0x84, 0x24, 0xe0, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0], 162, 1421, Img.Fn.f_4011a0.b162, 7,
    (fun tsc pf => (StepEffectAt.of_models (fun _ => (mov_m64_imm32_effect_step_data 0x4036c7 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_models (fun _ => (mov_m64_imm32_effect_exact_data 0x4036c7 0x48 (by decide +kernel) (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0x0)) tsc pf))

noncomputable def prepRow4036d3 : DeadlinesGateSite :=
  dl_prep_site 0x4036d3, [0x48, 0x8d, 0xbc, 0x24, 0xe0, 0x1, 0x0, 0x0], 162, 1422, Img.Fn.f_4011a0.b162, 9,
    (fun tsc pf => (StepEffectAt.of_model (lea_r64_effect_step 0x4036d3 0x48 (by decide +kernel) 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf)),
    (fun tsc pf => (StepExactAt.of_model (lea_r64_effect_exact 0x4036d3 0x48 (by decide +kernel) 7 (.sib 4 none 0 (.d32 0x1e0)) (by decide +kernel) (by decide +kernel) (by decide +kernel)) tsc pf))

end ProvableZdr.Gate.Proof.Launch
