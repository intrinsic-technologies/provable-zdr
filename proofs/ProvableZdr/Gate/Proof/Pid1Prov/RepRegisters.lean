import ProvableZdr.Gate.Census.SpecialRows

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open CallSetup Census

inductive RepForm where
  | stosb | stosq | movsb | movsq

def RepForm.width : RepForm → Nat
  | .stosb | .movsb => 1
  | .stosq | .movsq => 8

def RepForm.encoding : RepForm → List UInt8
  | .stosb => [0xf3, 0xaa]
  | .stosq => [0xf3, 0x48, 0xab]
  | .movsb => [0xf3, 0xa4]
  | .movsq => [0xf3, 0x48, 0xa5]

def RepForm.pre (form : RepForm) (pc : BitVec 64) : KernelState → Prop :=
  match form with
  | .stosb | .stosq => ForAllInputs (RepStosStepPre pc form.width)
  | .movsb | .movsq => ForAllInputs (RepMovsStepPre pc form.width)

def RepForm.effect (form : RepForm) (pc : BitVec 64) : KernelState → X86Proofs.Effect :=
  match form with
  | .stosb | .stosq => repStosStepEffect (8 * form.width) pc form.encoding.length
  | .movsb | .movsq => repMovsStepEffect (8 * form.width) pc form.encoding.length

private theorem RepForm.models (form : RepForm) (pc : BitVec 64) (i : StepInputs) :
    StepEffectRepAt i.tsc i.pageFaultPresent (form.pre pc) (codeRange pc form.encoding)
      (form.effect pc) repStepFlag ∧
    StepExactRepAt i.tsc i.pageFaultPresent (form.pre pc) (codeRange pc form.encoding) (form.effect pc) := by
  cases form with
  | stosb =>
    exact ⟨StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 1)
          (fun hs => StepEffectRep.repStosStep (rep_stosb_zero_effect_step_data pc)
            (rep_stosb_iter_effect_step_data hs pc) fun _ h => h.rcx) _ _,
      StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 1)
          (fun hs => StepExactRep.repStosStep (rep_stosb_zero_effect_exact_data pc)
            (rep_stosb_iter_effect_exact_data hs pc) fun _ h => h.rcx) _ _⟩
  | stosq =>
    exact ⟨StepEffectRepAt.of_stringModel (pre := RepStosStepPre pc 8)
        (fun hs => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data pc 0x48 (by decide))
          (rep_stosq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) _ _,
      StepExactRepAt.of_stringModel (pre := RepStosStepPre pc 8)
        (fun hs => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data pc 0x48 (by decide))
          (rep_stosq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) _ _⟩
  | movsb =>
    exact ⟨StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
        (fun hs => StepEffectRep.repMovsStep (rep_movsb_zero_effect_step_data pc)
          (rep_movsb_iter_effect_step_data hs pc) fun _ h => h.rcx) _ _,
      StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 1)
        (fun hs => StepExactRep.repMovsStep (rep_movsb_zero_effect_exact_data pc)
          (rep_movsb_iter_effect_exact_data hs pc) fun _ h => h.rcx) _ _⟩
  | movsq =>
    exact ⟨StepEffectRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
        (fun hs => StepEffectRep.repMovsStep (rep_movsq_zero_effect_step_data pc 0x48 (by decide))
          (rep_movsq_iter_effect_step_data hs pc 0x48 (by decide)) fun _ h => h.rcx) _ _,
      StepExactRepAt.of_stringModel (pre := RepMovsStepPre pc 8)
        (fun hs => StepExactRep.repMovsStep (rep_movsq_zero_effect_exact_data pc 0x48 (by decide))
          (rep_movsq_iter_effect_exact_data hs pc 0x48 (by decide)) fun _ h => h.rcx) _ _⟩

def RepRegisters (pc : BitVec 64) (width : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = pc →
    Engine.step P s (.run i) = .next u es → u.RIP = s.RIP →
    s.regValue .rcx ≠ 0 ∧ u.regValue .rcx = s.regValue .rcx - 1 ∧
      u.regValue .rdi = s.regValue .rdi + BitVec.ofNat 64 width

theorem repRegisters (form : RepForm) (pc : BitVec 64)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000)
    (code : ∀ a ∈ codeRange pc form.encoding, a ∈ Img.code)
    (guard : ∀ {s : KernelState}, Control.GateInstruction s → s.RIP = pc → ∀ i : StepInputs,
      form.pre pc (attemptState s i.bits)) : RepRegisters pc form.width := by
  intro h s w i u es inv sel atPC step same
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt sel (atPC ▸ lo) (atPC ▸ hi)
  obtain ⟨task, live, _⟩ := machine.user sel
  have fetch := machine.fetch sel code
  have free : refusalFree form.encoding = true := by cases form <;> decide
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP form.encoding) s from atPC ▸ fetch)
    (refusalFree_ne_nil free) (by cases form <;> decide)
  obtain ⟨effect, exactStep⟩ := form.models pc i
  obtain ⟨v, actual, _, _, holds, _⟩ := engineStep_of_stepEffectRep s pid1 task i live (gate.mid i)
    effect exactStep fetch (guard gate atPC i) (refusal_of_codeAt s _ free encoded low)
  cases (Step.Result.next.inj (actual.symm.trans step)).1
  have neq : pc + BitVec.ofNat 64 form.encoding.length ≠ pc := by
    cases form <;> intro h <;>
      first | (change pc + 2 = pc at h; bv_omega) | (change pc + 3 = pc at h; bv_omega)
  by_cases zero : rcx.read s = 0
  · have ip : u.RIP = pc + BitVec.ofNat 64 form.encoding.length := by
      have stepIP := holds.rip
      change u.RIP = (form.effect pc (attemptState s i.bits)).rip at stepIP
      cases form <;> simpa only [RepForm.effect, RepForm.encoding, List.length_cons, List.length_nil,
        repStosStepEffect, repMovsStepEffect, show rcx.read (attemptState s i.bits) = 0 from zero, ite_true] using stepIP
    exact (neq (ip.symm.trans (same.trans atPC))).elim
  · refine ⟨zero, ?_⟩
    have writes := holds.writes
    cases form <;> simp only [RepForm.effect, RepForm.width, RepForm.encoding,
      repStosStepEffect, repMovsStepEffect, show rcx.read (attemptState s i.bits) ≠ 0 from zero,
      ite_false] at writes
    · exact ⟨writes.2.1, writes.1⟩
    · exact ⟨writes.2.1, writes.1⟩
    · exact ⟨writes.2.2.1, writes.2.1⟩
    · exact ⟨writes.2.2.1, writes.2.1⟩


open X86Proofs.CFG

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

theorem registers40003b : RepRegisters 0x40003b 8 :=
  repRegisters .stosq 0x40003b (by decide) (by decide) (by text_sub 0x40003b, 3)
    (rep_pre Img.Fn.f_400014.fn, Img.place_f_400014, 2, 10, Img.Fn.f_400014.b2, 2)

theorem registers40005a : RepRegisters 0x40005a 1 :=
  repRegisters .stosb 0x40005a (by decide) (by decide) (by text_sub 0x40005a, 2)
    (rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 1, 4, Img.Fn.f_400047.b1, 2)

theorem registers40006d : RepRegisters 0x40006d 1 :=
  repRegisters .stosb 0x40006d (by decide) (by decide) (by text_sub 0x40006d, 2)
    (rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 3, 8, Img.Fn.f_400047.b3, 2)

theorem registers400080 : RepRegisters 0x400080 1 :=
  repRegisters .stosb 0x400080 (by decide) (by decide) (by text_sub 0x400080, 2)
    (rep_pre Img.Fn.f_400047.fn, Img.place_f_400047, 5, 12, Img.Fn.f_400047.b5, 2)

theorem registers4000a7 : RepRegisters 0x4000a7 1 :=
  repRegisters .stosb 0x4000a7 (by decide) (by decide) (by text_sub 0x4000a7, 2)
    (rep_pre Img.Fn.f_400083.fn, Img.place_f_400083, 3, 7, Img.Fn.f_400083.b3, 2)

theorem registers406704 : RepRegisters 0x406704 1 :=
  repRegisters .stosb 0x406704 (by decide) (by decide) (by text_sub 0x406704, 2)
    (rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 1, 14, Img.Fn.f_4066d0.b1, 2)

theorem registers406709 : RepRegisters 0x406709 8 :=
  repRegisters .stosq 0x406709 (by decide) (by decide) (by text_sub 0x406709, 3)
    (rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 3, 16, Img.Fn.f_4066d0.b3, 2)

theorem registers40670f : RepRegisters 0x40670f 1 :=
  repRegisters .stosb 0x40670f (by decide) (by decide) (by text_sub 0x40670f, 2)
    (rep_pre Img.Fn.f_4066d0.fn, Img.place_f_4066d0, 5, 18, Img.Fn.f_4066d0.b5, 2)

theorem registers406807 : RepRegisters 0x406807 1 :=
  repRegisters .movsb 0x406807 (by decide) (by decide) (by text_sub 0x406807, 2)
    (rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 1, 7, Img.Fn.f_4067f0.b1, 3)

theorem registers406813 : RepRegisters 0x406813 8 :=
  repRegisters .movsq 0x406813 (by decide) (by decide) (by text_sub 0x406813, 3)
    (rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 3, 11, Img.Fn.f_4067f0.b3, 3)

theorem registers40681c : RepRegisters 0x40681c 1 :=
  repRegisters .movsb 0x40681c (by decide) (by decide) (by text_sub 0x40681c, 2)
    (rep_pre Img.Fn.f_4067f0.fn, Img.place_f_4067f0, 5, 14, Img.Fn.f_4067f0.b5, 3)

end ProvableZdr.Gate.Proof.Census.Prov
