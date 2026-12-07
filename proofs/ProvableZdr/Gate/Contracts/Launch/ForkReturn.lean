import ProvableZdr.Gate.Contracts.Launch.ClockRun
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs

/-- At the fork wrapper's RET, the stack word saved by the launch call selects
the TEST instruction. The parent's signed fork result survives the engine step. -/
theorem fork_wrapper_return {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x400216) (i : StepInputs)
    (read : Readable s.external (stackPtr s) 8)
    (saved : memLoad s.external (stackPtr s) 64 = 0x4037aa) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x4037aa ∧
      u.regValue .rax = s.regValue .rax := by
  have bytes : ∀ x ∈ codeRange 0x400216 [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x216 1 <;> decide +kernel
  let m := inv.endpoint.refined.machine
  obtain ⟨ref, user, _⟩ := m.user active
  have ready := (m.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide +kernel) i
  have code := m.fetch active bytes
  have free := refusal_of_codeAt s [0xc3] (by decide +kernel)
    (by rw [pc]; exact fun k hk => (code _ (mem_codeRange _ _ k hk)).2)
    (by rw [pc]; decide +kernel)
  let a := attemptState s i.bits
  have pre := (forAllInputs_dataRetPre (s := a) (p := 0x400216) pc).mpr
    ⟨read, by change (memLoad s.external (stackPtr s) 64).toNat < LinuxUserProofs.Memory.userLimit; rw [saved]; decide⟩
  obtain ⟨u, ran, _, holds, _⟩ := engineStep_of_stepExact s pid1 ref i user ready
    (StepEffectAt.of_models (fun _ => ret_effect_step_data 0x400216) i.tsc i.pageFaultPresent)
    (StepExactAt.of_models (fun _ => ret_effect_exact_data 0x400216) i.tsc i.pageFaultPresent)
    code pre free
  exact ⟨u, ran, holds.rip.trans saved, holds.agrees.agree (.reg 0) (by simp) rfl⟩

end ProvableZdr.Gate.Proof
