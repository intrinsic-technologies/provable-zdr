import ProvableZdr.Gate.Contracts.Wire.MainStoreRun
import X86Proofs.Lift.Generated.Footprints.Inc

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- The accepted INC immediately before the REP counter store advances RAX
by one in the actual kernel state and leaves kernel data unchanged. -/
theorem reply_counter_increment {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = 0x400f9f) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400fa2 ∧
      u.regValue .rax = s.regValue .rax + 1 ∧ u.external = s.external := by
  let bytes : List UInt8 := [0x48,0xff,0xc0]
  have machine := inv.endpoint.refined.machine
  have gate := machine.gateAt active (pc ▸ (by decide)) (pc ▸ (by decide))
  have textIn : ∀ x ∈ codeRange 0x400f9f bytes, x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xf9f 3 <;> decide +kernel
  have fetch := machine.fetch active textIn
  have code : CodeIn (codeRange s.RIP bytes) s := pc ▸ fetch
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  obtain ⟨task,live,_⟩ := machine.user active
  obtain ⟨u,run,_,holds,ext⟩ := engineStep_of_stepExact s pid1 task i live
    (gate.ready (pc ▸ (by decide)) i)
    (StepEffectAt.of_model (inc_r64_effect_step 0x400f9f 0x48 0xc0 (by decide) (by decide) (by decide)) _ _)
    (StepExactAt.of_model (inc_r64_effect_exact 0x400f9f 0x48 0xc0 (by decide) (by decide) (by decide)) _ _)
    fetch pc (refusal_of_codeAt s bytes (by decide) encoded low)
  exact ⟨u,run,holds.rip,holds.writes,ext⟩

end ProvableZdr.Gate.Proof.GateCase
