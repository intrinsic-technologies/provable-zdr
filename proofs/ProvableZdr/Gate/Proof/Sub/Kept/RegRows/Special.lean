import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Base
import ProvableZdr.Gate.Img.Fn.f_400014
import ProvableZdr.Gate.Img.Fn.f_400047
import ProvableZdr.Gate.Img.Fn.f_400083
import ProvableZdr.Gate.Img.Fn.f_400980
import ProvableZdr.Gate.Img.Fn.f_4011a0
import ProvableZdr.Gate.Img.Fn.f_405e70
import ProvableZdr.Gate.Img.Fn.f_4066d0
import ProvableZdr.Gate.Img.Fn.f_4067f0

/-! # Register rows of the 18 special census PCs

The REP string instructions (`rcx`, `rsi`, `rdi`), the two `call *%r12` (`rsp`) and the five
indexed switch jumps (no register). Counterpart of `Census.SpecialRows`; the switch sites are
private there and are restated here as in `WriteCensus.SpecialRows`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Special
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup Census Sub.Kept

local macro "text_sub " pc:num "," len:num : tactic =>
  `(tactic| apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) ($pc - 0x400000) $len <;> decide +kernel)

local macro "rep_pre " fnTerm:term "," placeTerm:term "," blk:num "," idx:num "," bodyTerm:term "," depth:num : term =>
  `(fun {s} g atPC i => by
      have loc : Control.locate s.RIP = some ⟨⟨$fnTerm, $placeTerm⟩, $blk, $idx, $bodyTerm $placeTerm⟩ := by
        rw [atPC]; kernel_rfl
      have h := g.pre loc i
      rw [atPC] at h
      exact lifted_pre h, $depth)

/-! ### REP string instructions -/

theorem reg40003b : RegSpec 0x40003b [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosq 0x40003b (hcode := by text_sub 0x40003b, 3)
    (hpre := rep_pre Img.Fn.f_400014.fn, Img.place_f_400014, 2, 10, Img.Fn.f_400014.b2, 2)

theorem reg40005a : RegSpec 0x40005a [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosb 0x40005a (hcode := by text_sub 0x40005a, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 1, 4, Img.Fn.f_400047.b1, 2)

theorem reg40006d : RegSpec 0x40006d [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosb 0x40006d (hcode := by text_sub 0x40006d, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 3, 8, Img.Fn.f_400047.b3, 2)

theorem reg400080 : RegSpec 0x400080 [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosb 0x400080 (hcode := by text_sub 0x400080, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 5, 12, Img.Fn.f_400047.b5, 2)

theorem reg4000a7 : RegSpec 0x4000a7 [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosb 0x4000a7 (hcode := by text_sub 0x4000a7, 2)
    (hpre := rep_pre Img.Fn.f_400083.fn, Img.place_f_400083, 3, 7, Img.Fn.f_400083.b3, 2)

theorem reg406704 : RegSpec 0x406704 [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosb 0x406704 (hcode := by text_sub 0x406704, 2)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 1, 14, Img.Fn.f_4066d0.b1, 2)

theorem reg406709 : RegSpec 0x406709 [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosq 0x406709 (hcode := by text_sub 0x406709, 3)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 3, 16, Img.Fn.f_4066d0.b3, 2)

theorem reg40670f : RegSpec 0x40670f [.rcx, .rsi, .rdi] :=
  regSpec_rep_stosb 0x40670f (hcode := by text_sub 0x40670f, 2)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 5, 18, Img.Fn.f_4066d0.b5, 2)

theorem reg406807 : RegSpec 0x406807 [.rcx, .rsi, .rdi] :=
  regSpec_rep_movsb 0x406807 (hcode := by text_sub 0x406807, 2)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 1, 7, Img.Fn.f_4067f0.b1, 3)

theorem reg406813 : RegSpec 0x406813 [.rcx, .rsi, .rdi] :=
  regSpec_rep_movsq 0x406813 (hcode := by text_sub 0x406813, 3)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 3, 11, Img.Fn.f_4067f0.b3, 3)

theorem reg40681c : RegSpec 0x40681c [.rcx, .rsi, .rdi] :=
  regSpec_rep_movsb 0x40681c (hcode := by text_sub 0x40681c, 2)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 5, 14, Img.Fn.f_4067f0.b5, 3)

/-! ### `call *%r12` -/

theorem reg40342c : RegSpec 0x40342c [.rsp] := regSpec_call
theorem reg403444 : RegSpec 0x403444 [.rsp] := regSpec_call

/-! ### Indexed switch jumps -/

private noncomputable def site_mainOp : GateEffectSite :=
  GateEffectSite.ofModels 0x400bd7 [0xff, 0x24, 0xc5, 0x0, 0x70, 0x40, 0x0]
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 39, 129, Img.Fn.f_400980.b39 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400bd7 (.abs (some 0) 3 0x407000) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400bd7 (.abs (some 0) 3 0x407000) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl) (by text_sub 0x400bd7, 7)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1) (by intro s; rfl)

private noncomputable def site_mainTag : GateEffectSite :=
  GateEffectSite.ofModels 0x400c02 [0xff, 0x24, 0xc5, 0x30, 0x70, 0x40, 0x0]
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 43, 136, Img.Fn.f_400980.b43 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400c02 (.abs (some 0) 3 0x407030) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400c02 (.abs (some 0) 3 0x407030) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl) (by text_sub 0x400c02, 7)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1) (by intro s; rfl)

private noncomputable def site_mainPhase : GateEffectSite :=
  GateEffectSite.ofModels 0x400d21 [0xff, 0x24, 0xc5, 0x58, 0x70, 0x40, 0x0]
    ⟨⟨Img.Fn.f_400980.fn, Img.place_f_400980⟩, 72, 194, Img.Fn.f_400980.b72 Img.place_f_400980⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x400d21 (.abs (some 0) 3 0x407058) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x400d21 (.abs (some 0) 3 0x407058) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl) (by text_sub 0x400d21, 7)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1) (by intro s; rfl)

private noncomputable def site_phase : GateEffectSite :=
  GateEffectSite.ofModels 0x4011c0 [0xff, 0x24, 0xc5, 0x78, 0x70, 0x40, 0x0]
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 1, 11, Img.Fn.f_4011a0.b1 Img.place_f_4011a0⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_effect_step_data 0x4011c0 (.abs (some 0) 3 0x407078) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_effect_exact_data 0x4011c0 (.abs (some 0) 3 0x407078) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl) (by text_sub 0x4011c0, 7)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1) (by intro s; rfl)

private noncomputable def site_panicFormat : GateEffectSite :=
  GateEffectSite.ofModels 0x405ef2 [0x42, 0xff, 0x24, 0xc5, 0xa8, 0x70, 0x40, 0x0]
    ⟨⟨Img.Fn.f_405e70.fn, Img.place_f_405e70⟩, 10, 36, Img.Fn.f_405e70.b10 Img.place_f_405e70⟩
    (fun t p => StepEffectAt.of_models (fun _ => jmp_m64_rex_effect_step_data 0x405ef2 0x42 (by decide +kernel) (.abs (some 8) 3 0x4070a8) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ => jmp_m64_rex_effect_exact_data 0x405ef2 0x42 (by decide +kernel) (.abs (some 8) 3 0x4070a8) (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl) (by text_sub 0x405ef2, 8)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1) (by intro s; rfl)

theorem reg400bd7 : RegSpec 0x400bd7 [] := regSpec_gate site_mainOp []
theorem reg400c02 : RegSpec 0x400c02 [] := regSpec_gate site_mainTag []
theorem reg400d21 : RegSpec 0x400d21 [] := regSpec_gate site_mainPhase []
theorem reg4011c0 : RegSpec 0x4011c0 [] := regSpec_gate site_phase []
theorem reg405ef2 : RegSpec 0x405ef2 [] := regSpec_gate site_panicFormat []

def rows : List (Nat × List X86.Syntax.Reg) :=
  [ (0x40003b, [.rcx, .rsi, .rdi])
  , (0x40005a, [.rcx, .rsi, .rdi])
  , (0x40006d, [.rcx, .rsi, .rdi])
  , (0x400080, [.rcx, .rsi, .rdi])
  , (0x4000a7, [.rcx, .rsi, .rdi])
  , (0x406704, [.rcx, .rsi, .rdi])
  , (0x406709, [.rcx, .rsi, .rdi])
  , (0x40670f, [.rcx, .rsi, .rdi])
  , (0x406807, [.rcx, .rsi, .rdi])
  , (0x406813, [.rcx, .rsi, .rdi])
  , (0x40681c, [.rcx, .rsi, .rdi])
  , (0x40342c, [.rsp])
  , (0x403444, [.rsp])
  , (0x400bd7, [])
  , (0x400c02, [])
  , (0x400d21, [])
  , (0x4011c0, [])
  , (0x405ef2, []) ]

theorem rows_spec : RegRegion rows :=
  regRegion_cons reg40003b <|
  regRegion_cons reg40005a <|
  regRegion_cons reg40006d <|
  regRegion_cons reg400080 <|
  regRegion_cons reg4000a7 <|
  regRegion_cons reg406704 <|
  regRegion_cons reg406709 <|
  regRegion_cons reg40670f <|
  regRegion_cons reg406807 <|
  regRegion_cons reg406813 <|
  regRegion_cons reg40681c <|
  regRegion_cons reg40342c <|
  regRegion_cons reg403444 <|
  regRegion_cons reg400bd7 <|
  regRegion_cons reg400c02 <|
  regRegion_cons reg400d21 <|
  regRegion_cons reg4011c0 <|
  regRegion_cons reg405ef2 <|
  regRegion_nil

end ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Special
