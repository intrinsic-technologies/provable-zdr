import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Img.Fn.f_400014
import ProvableZdr.Gate.Img.Fn.f_400047
import ProvableZdr.Gate.Img.Fn.f_400083
import ProvableZdr.Gate.Img.Fn.f_400980
import ProvableZdr.Gate.Img.Fn.f_4011a0
import ProvableZdr.Gate.Img.Fn.f_405e70
import ProvableZdr.Gate.Img.Fn.f_4066d0
import ProvableZdr.Gate.Img.Fn.f_4067f0

/-! # Special write-footprint rows: 11 REP sites, 2 `call *%r12` sites, and 5 switch sites

Exact counterpart of `ProvableZdr.Gate.Proof.Census.SpecialRows` for `WriteSpec`. -/

namespace ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM CallSetup Census WriteCensus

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

/-! ### 1. Eleven `REP` string instruction rows -/

theorem w40003b : WriteSpec 0x40003b (.rep 8) :=
  writeSpec_of_rep_stosq 0x40003b (hcode := by text_sub 0x40003b, 3)
    (hpre := rep_pre Img.Fn.f_400014.fn, Img.place_f_400014, 2, 10, Img.Fn.f_400014.b2, 2)

theorem w40005a : WriteSpec 0x40005a (.rep 1) :=
  writeSpec_of_rep_stosb 0x40005a (hcode := by text_sub 0x40005a, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 1, 4, Img.Fn.f_400047.b1, 2)

theorem w40006d : WriteSpec 0x40006d (.rep 1) :=
  writeSpec_of_rep_stosb 0x40006d (hcode := by text_sub 0x40006d, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 3, 8, Img.Fn.f_400047.b3, 2)

theorem w400080 : WriteSpec 0x400080 (.rep 1) :=
  writeSpec_of_rep_stosb 0x400080 (hcode := by text_sub 0x400080, 2)
    (hpre := rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 5, 12, Img.Fn.f_400047.b5, 2)

theorem w4000a7 : WriteSpec 0x4000a7 (.rep 1) :=
  writeSpec_of_rep_stosb 0x4000a7 (hcode := by text_sub 0x4000a7, 2)
    (hpre := rep_pre Img.Fn.f_400083.fn, Img.place_f_400083, 3, 7, Img.Fn.f_400083.b3, 2)

theorem w406704 : WriteSpec 0x406704 (.rep 1) :=
  writeSpec_of_rep_stosb 0x406704 (hcode := by text_sub 0x406704, 2)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 1, 14, Img.Fn.f_4066d0.b1, 2)

theorem w406709 : WriteSpec 0x406709 (.rep 8) :=
  writeSpec_of_rep_stosq 0x406709 (hcode := by text_sub 0x406709, 3)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 3, 16, Img.Fn.f_4066d0.b3, 2)

theorem w40670f : WriteSpec 0x40670f (.rep 1) :=
  writeSpec_of_rep_stosb 0x40670f (hcode := by text_sub 0x40670f, 2)
    (hpre := rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 5, 18, Img.Fn.f_4066d0.b5, 2)

theorem w406807 : WriteSpec 0x406807 (.rep 1) :=
  writeSpec_of_rep_movsb 0x406807 (hcode := by text_sub 0x406807, 2)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 1, 7, Img.Fn.f_4067f0.b1, 3)

theorem w406813 : WriteSpec 0x406813 (.rep 8) :=
  writeSpec_of_rep_movsq 0x406813 (hcode := by text_sub 0x406813, 3)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 3, 11, Img.Fn.f_4067f0.b3, 3)

theorem w40681c : WriteSpec 0x40681c (.rep 1) :=
  writeSpec_of_rep_movsb 0x40681c (hcode := by text_sub 0x40681c, 2)
    (hpre := rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 5, 14, Img.Fn.f_4067f0.b5, 3)

/-! ### 2. Two `call *%r12` rows -/

theorem w40342c : WriteSpec 0x40342c (.call 3) := writeSpec_of_call
theorem w403444 : WriteSpec 0x403444 (.call 3) := writeSpec_of_call

/-! ### 3. Five indexed switch rows (`jmp *table(,%rax,8)`) — zero memory writes -/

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

theorem w400bd7 : WriteSpec 0x400bd7 .none := writeSpec_gate_none site_mainOp
theorem w400c02 : WriteSpec 0x400c02 .none := writeSpec_gate_none site_mainTag
theorem w400d21 : WriteSpec 0x400d21 .none := writeSpec_gate_none site_mainPhase
theorem w4011c0 : WriteSpec 0x4011c0 .none := writeSpec_gate_none site_phase
theorem w405ef2 : WriteSpec 0x405ef2 .none := writeSpec_gate_none site_panicFormat

/-! ### Combined special region (18 PCs) -/

def entries : List (BitVec 64 × WriteKind) :=
  [ (0x40003b, .rep 8)
  , (0x40005a, .rep 1)
  , (0x40006d, .rep 1)
  , (0x400080, .rep 1)
  , (0x4000a7, .rep 1)
  , (0x406704, .rep 1)
  , (0x406709, .rep 8)
  , (0x40670f, .rep 1)
  , (0x406807, .rep 1)
  , (0x406813, .rep 8)
  , (0x40681c, .rep 1)
  , (0x40342c, .call 3)
  , (0x403444, .call 3)
  , (0x400bd7, .none)
  , (0x400c02, .none)
  , (0x400d21, .none)
  , (0x4011c0, .none)
  , (0x405ef2, .none)
  ]

theorem write_region : WriteRegion entries := by
  intro p mem
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w40003b
  · exact w40005a
  · exact w40006d
  · exact w400080
  · exact w4000a7
  · exact w406704
  · exact w406709
  · exact w40670f
  · exact w406807
  · exact w406813
  · exact w40681c
  · exact w40342c
  · exact w403444
  · exact w400bd7
  · exact w400c02
  · exact w400d21
  · exact w4011c0
  · exact w405ef2

end ProvableZdr.Gate.Proof.WriteCensus.SpecialRows
