import ProvableZdr.Gate.Contracts.Wire.AttestMemcpyHistory

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.Platform LinuxUser.Machine Loader Elf CryptoBridge
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup
open ProvableZdr.Gate.Contracts.Wire

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

def MemcpyCalleeRegs (s u : KernelState) : Prop :=
  ∀ r ∈ ([3, 4, 5, 12, 13, 14, 15] : List (BitVec 5)), u.GPR[gprIndex r] = s.GPR[gprIndex r]

private theorem plain_text_code (op : MemcpyPlain) : ∀ x ∈ codeRange op.pc op.bytes, x ∈ Img.code := by
  cases op with
  | save => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f0 3 <;> decide +kernel
  | low => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f3 3 <;> decide +kernel
  | neg => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f6 3 <;> decide +kernel
  | align => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67f9 4 <;> decide +kernel
  | cmp => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x67fd 3 <;> decide +kernel
  | choose => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6800 4 <;> decide +kernel
  | leadCount => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6804 3 <;> decide +kernel
  | subtract => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6809 3 <;> decide +kernel
  | wordCount => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x680c 3 <;> decide +kernel
  | divide => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x680f 4 <;> decide +kernel
  | remainder => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6816 3 <;> decide +kernel
  | tailCount => apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6819 3 <;> decide +kernel

theorem memcpy_plain_step_callee {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (op : MemcpyPlain) (pc : s.RIP = op.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ MemcpyCalleeRegs s u := by
  have esNil : es = [] := by
    have gate := m.gateAt active (by rw [pc]; cases op <;> decide) (by rw [pc]; cases op <;> decide)
    have hsi : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [pc]; cases op <;> decide
    have ⟨task, exec, _⟩ := m.user active
    have fetch := m.fetch active (plain_text_code op)
    have hfree : refusalFree op.bytes = true := by cases op <;> decide
    have hsh : op.bytes.length < 2 ^ 32 := by cases op <;> decide
    obtain ⟨enc, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP op.bytes) s by rw [pc]; exact fetch)
      (refusalFree_ne_nil hfree) hsh
    cases op with
    | save =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | low =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | neg =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (neg_r32_rex_effect_step 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
        (StepExactAt.of_model (neg_r32_rex_effect_exact 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | align =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
        (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | cmp =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | choose =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (StepEffect.atFlags fun c => cmov_r64_r64_effect_step 0x406800 2 0x4c (by decide) 0xc2 (by decide) c) _ _)
        (StepExactAt.of_model (StepExact.atFlags fun c => cmov_r64_r64_effect_exact 0x406800 2 0x4c (by decide) 0xc2 (by decide) c) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | leadCount =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | subtract =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (sub_r64_r64_effect_step 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (sub_r64_r64_effect_exact 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | wordCount =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | divide =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
        (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | remainder =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (and_r32_imm8_effect_step 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (and_r32_imm8_effect_exact 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
    | tailCount =>
      obtain ⟨_, st, _, _, _⟩ := engineStep_of_stepExact s pid1 task i exec (gate.ready hsi i)
        (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
        (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
        fetch pc (refusal_of_codeAt s _ hfree enc low)
      exact (Step.Result.next.inj (st.symm.trans ran)).2.symm
  refine ⟨esNil, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  cases op with
  | save =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .save) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x4067f0 0x48 0xf8 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | low =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .low) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r32_r32_rex_effect_step 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r32_r32_rex_effect_exact 0x4067f3 0x41 0xc0 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | neg =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .neg) (by decide) (by decide)
      (StepEffectAt.of_model (neg_r32_rex_effect_step 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (neg_r32_rex_effect_exact 0x4067f6 0x41 0xd8 (by decide) (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | align =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .align) (by decide) (by decide)
      (StepEffectAt.of_model (and_r32_imm8_rex_effect_step 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (and_r32_imm8_rex_effect_exact 0x4067f9 0x41 0xe0 0x7 (by decide) (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | cmp =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .cmp) (by decide) (by decide)
      (StepEffectAt.of_model (cmp_r64_r64_effect_step 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (cmp_r64_r64_effect_exact 0x4067fd 0x4c 0xc2 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | choose =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .choose) (by decide) (by decide)
      (StepEffectAt.of_model (StepEffect.atFlags fun c => cmov_r64_r64_effect_step 0x406800 2 0x4c (by decide) 0xc2 (by decide) c) _ _)
      (StepExactAt.of_model (StepExact.atFlags fun c => cmov_r64_r64_effect_exact 0x406800 2 0x4c (by decide) 0xc2 (by decide) c) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | leadCount =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .leadCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406804 0x4c 0xc1 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | subtract =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .subtract) (by decide) (by decide)
      (StepEffectAt.of_model (sub_r64_r64_effect_step 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (sub_r64_r64_effect_exact 0x406809 0x4c 0xc2 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | wordCount =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .wordCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x40680c 0x48 0xd1 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | divide =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .divide) (by decide) (by decide)
      (StepEffectAt.of_model (shr_r64_imm8_effect_step 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
      (StepExactAt.of_model (shr_r64_imm8_effect_exact 0x40680f 0x48 0xe9 0x3 (by decide) (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | remainder =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .remainder) (by decide) (by decide)
      (StepEffectAt.of_model (and_r32_imm8_effect_step 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (and_r32_imm8_effect_exact 0x406816 0xe2 0x7 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl
  | tailCount =>
    obtain ⟨eff, _⟩ := attest_plain_effect m active pc i ran (by decide) (plain_text_code .tailCount) (by decide) (by decide)
      (StepEffectAt.of_model (mov_r64_r64_effect_step 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
      (StepExactAt.of_model (mov_r64_r64_effect_exact 0x406819 0x48 0xd1 (by decide) (by decide)) _ _)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact eff.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl

private def memcpyPartCode : MemcpyPart → List UInt8
  | .words => [0xf3, 0x48, 0xa5]
  | _ => [0xf3, 0xa4]

private theorem memcpy_rep_site_facts (p : MemcpyPart) {s : KernelState} (i : StepInputs)
    (gate : Control.GateInstruction s) (pc : s.RIP = p.pc) :
    (∀ x ∈ codeRange p.pc (memcpyPartCode p), x ∈ Img.code) ∧
    ForAllInputs (RepMovsStepPre p.pc p.width) (attemptState s i.bits) := by
  cases p with
  | lead =>
    have loc : Control.locate (Img.place_f_4067f0.pc Img.Fn.f_4067f0.code 7) = some
        ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 1, 7, Img.Fn.f_4067f0.b1 Img.place_f_4067f0⟩ := by kernel_rfl
    refine ⟨?_, ?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6807 2 <;> decide +kernel
    · have ip : s.RIP = Img.place_f_4067f0.pc Img.Fn.f_4067f0.code 7 := pc
      exact ((gate.pre (ip.symm ▸ loc) i).2.2.2.1 ip).1
  | words =>
    have loc : Control.locate (Img.place_f_4067f0.pc Img.Fn.f_4067f0.code 11) = some
        ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 3, 11, Img.Fn.f_4067f0.b3 Img.place_f_4067f0⟩ := by kernel_rfl
    refine ⟨?_, ?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x6813 3 <;> decide +kernel
    · have ip : s.RIP = Img.place_f_4067f0.pc Img.Fn.f_4067f0.code 11 := pc
      exact ((gate.pre (ip.symm ▸ loc) i).2.2.2.1 ip).1
  | tail =>
    have loc : Control.locate (Img.place_f_4067f0.pc Img.Fn.f_4067f0.code 14) = some
        ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 5, 14, Img.Fn.f_4067f0.b5 Img.place_f_4067f0⟩ := by kernel_rfl
    refine ⟨?_, ?_⟩
    · apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x681c 2 <;> decide +kernel
    · have ip : s.RIP = Img.place_f_4067f0.pc Img.Fn.f_4067f0.code 14 := pc
      exact ((gate.pre (ip.symm ▸ loc) i).2.2.2.1 ip).1

theorem memcpy_rep_step_callee {h s u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (p : MemcpyPart) (pc : s.RIP = p.pc) (i : StepInputs)
    (ran : Engine.step P s (.run i) = .next u es) :
    es = [] ∧ MemcpyCalleeRegs s u := by
  have gate := m.gateAt active (by rw [pc]; cases p <;> decide) (by rw [pc]; cases p <;> decide)
  obtain ⟨task, exec, _⟩ := m.user active
  obtain ⟨text, guard⟩ := memcpy_rep_site_facts p i gate pc
  have fetch := m.fetch active text
  have free : refusalFree (memcpyPartCode p) = true := by cases p <;> decide
  obtain ⟨placed, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP (memcpyPartCode p)) s by rw [pc]; exact fetch)
    (refusalFree_ne_nil free) (by cases p <;> decide)
  have allow := refusal_of_codeAt s (memcpyPartCode p) free placed low
  have effect : StepEffectRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepMovsStepPre p.pc p.width))
      (codeRange p.pc (memcpyPartCode p)) (repMovsStepEffect (8 * p.width) p.pc (memcpyPartCode p).length) repStepFlag := by
    cases p <;> first
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repMovsStep
          (rep_movsb_zero_effect_step_data _) (rep_movsb_iter_effect_step_data hs _) fun _ h => h.rcx) _ _
      | exact StepEffectRepAt.of_stringModel (fun hs => StepEffectRep.repMovsStep
          (rep_movsq_zero_effect_step_data _ 0x48 (by decide))
          (rep_movsq_iter_effect_step_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  have exactStep : StepExactRepAt i.tsc i.pageFaultPresent (ForAllInputs (RepMovsStepPre p.pc p.width))
      (codeRange p.pc (memcpyPartCode p)) (repMovsStepEffect (8 * p.width) p.pc (memcpyPartCode p).length) := by
    cases p <;> first
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repMovsStep
          (rep_movsb_zero_effect_exact_data _) (rep_movsb_iter_effect_exact_data hs _) fun _ h => h.rcx) _ _
      | exact StepExactRepAt.of_stringModel (fun hs => StepExactRep.repMovsStep
          (rep_movsq_zero_effect_exact_data _ 0x48 (by decide))
          (rep_movsq_iter_effect_exact_data hs _ 0x48 (by decide)) fun _ h => h.rcx) _ _
  obtain ⟨v, step, _, _, holds, _⟩ := engineStep_of_stepEffectRep s pid1 task i exec (gate.mid i)
    effect exactStep fetch guard allow
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  by_cases zero : rcx.read (attemptState s i.bits) = 0
  all_goals
    simp only [repMovsStepEffect, zero, ↓reduceIte] at holds
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact holds.agrees.agree (.reg _) (of_decide_eq_true rfl) rfl

end ProvableZdr.Gate.Proof.Receive
