import ProvableZdr.Gate.Contracts.Boot.Fetch
import LinuxUserProofs.Step.Effect
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Lift.Sections

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs

/-- Every successful PID-1 load executes the first MOV with arbitrary step inputs.
The original stack pointer is passed to gate_main, and the next instruction is
the measured control-stack pivot. -/
theorem startup_move_frame {b s} (loaded : sBoot installed gateElf b = some s) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400003 ∧
      u.regValue .rdi = s.regValue .rsp ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ fixedPart u = fixedPart s := by
  let img : X86Proofs.VM.Image KernelData := ⟨fun _ => none, fun _ => none, Img.code⟩
  have boot := boot_machine (img := img) rfl loaded
  obtain ⟨ref, user, _⟩ := boot.user
  have text : ∀ x ∈ codeRange 0x400000 [0x48, 0x89, 0xe7], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0 3 <;> decide +kernel
  have code : CodeIn (codeRange s.RIP [0x48, 0x89, 0xe7]) s := by
    rw [boot.entry]
    exact CodeIn.mono text boot.code
  obtain ⟨u, step, ready, holds, kernel⟩ := engineStep_of_stepExact_legacy0 s pid1 ref i
    user (boot.ready i) [0x48] 0x89 [0xe7] (by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact Or.inl (by unfold RexPrefix; decide))
    (legacyOpcode_of_check _ (by decide)) (by decide) (by decide)
    (StepEffectAt.of_model (mov_r64_r64_effect_step s.RIP 0x48 0xe7 (by decide) (by decide)) _ _)
    (StepExactAt.of_model (mov_r64_r64_effect_exact s.RIP 0x48 0xe7 (by decide) (by decide)) _ _)
    code rfl
  have pc : u.RIP = s.RIP + 3 := holds.rip
  exact ⟨u, step, by rw [pc, boot.entry]; decide, holds.writes, kernel, ready, holds.agrees.rest⟩

end ProvableZdr.Gate.Proof.Boot
