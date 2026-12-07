import ProvableZdr.Gate.Contracts.CallSetup.EffectRows
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Instructions.Branch.Triple
import LinuxUserProofs.Step.Models

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift CallSetup

/-- The compare reads the complete syscall return word and leaves the seed memory alone. -/
theorem attest_draw_cmp_frame {h s u i es} (m : Control.MachineControl h s) (live : Control.selected s)
    (pc : s.RIP = 0x401458) (step : Engine.step P s (.run i) = .next u es) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = decide (s.regValue .rax = 32) ∧
      u.external = s.external ∧ u.RIP = 0x40145c ∧ u.regValue .rbp = s.regValue .rbp := by
  obtain ⟨ref,user,_⟩ := m.user live
  have text : ∀ x ∈ codeRange 0x401458 [0x48,0x83,0xf8,0x20], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x1458 4 <;> decide +kernel
  have fetch := m.fetch live text
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP _) s from pc ▸ fetch) (by decide) (by decide)
  have ready := (m.gateAt live (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) i
  obtain ⟨_,run,_,holds,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (StepEffectAt.of_model (cmp_r64_imm8_effect_step 0x401458 0x48 0xf8 0x20 (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (cmp_r64_imm8_effect_exact 0x401458 0x48 0xf8 0x20 (by decide) (by decide) (by decide)) _ _)
    fetch pc (refusal_of_codeAt s _ (by decide) bytes low)
  cases (Step.Result.next.inj (run.symm.trans step)).1
  have zf := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - 32 == 0) at zf
  refine ⟨zf.trans ?_,mem,holds.rip,holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl⟩
  generalize s.regValue .rax = word
  by_cases zero : word - 32 = 0
  · have eq : word = 32 := by simpa [BitVec.sub_add_cancel] using congrArg (fun x : BitVec 64 => x + 32) zero
    simp [eq]
  · have ne : word ≠ 32 := fun eq => zero (by rw [eq]; decide)
    rw [beq_eq_false_iff_ne.mpr zero,decide_eq_false ne]

/-- The fallthrough to the seed block is possible exactly when the comparison set ZF. -/
theorem attest_draw_jne_frame {h s u i es} (m : Control.MachineControl h s) (live : Control.selected s)
    (pc : s.RIP = 0x40145c) (step : Engine.step P s (.run i) = .next u es) :
    (u.RIP = 0x401462 ↔ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true) ∧ u.external = s.external ∧
      u.regValue .rbp = s.regValue .rbp := by
  obtain ⟨ref,user,_⟩ := m.user live
  have text : ∀ x ∈ codeRange 0x40145c [0x0f,0x85,0x7b,0x43,0,0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x145c 6 <;> decide +kernel
  have fetch := m.fetch live text
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP _) s from pc ▸ fetch) (by decide) (by decide)
  have ready := (m.gateAt live (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) i
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨_,run,_,holds,mem⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (jcc_rel32_effect_step (σ := KernelData) 0x40145c 5 0x437b)
    (jcc_rel32_effect_exact (σ := KernelData) 0x40145c 5 0x437b)
    fetch ⟨pc,fun _ => by change (0x4057dd : Nat) < 2^47; decide⟩ (refusal_of_codeAt s _ (by decide) bytes low)
  cases (Step.Result.next.inj (run.symm.trans step)).1
  have ip := holds.rip
  change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x4057dd else 0x401462) at ip
  rw [condHolds_5] at ip
  refine ⟨?_,mem,holds.agrees.agree (.reg 5) (of_decide_eq_true rfl) rfl⟩
  cases zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF <;> simp [ip,zf]

end ProvableZdr.Gate.Proof.Receive
