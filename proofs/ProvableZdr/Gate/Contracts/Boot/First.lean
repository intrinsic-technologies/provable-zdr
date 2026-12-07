import ProvableZdr.Gate.Contracts.Boot.Image
import ProvableZdr.Gate.LinuxLemmas.Loader
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.Step.Effect
import X86Proofs.Instructions.Mov.Triple

namespace ProvableZdr.Gate.Qemu
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open X86.UserProcess X86Proofs

private def entryImage : X86Proofs.VM.Image KernelData :=
  ⟨fun _ => none, fun _ => none, codeRange 0x400000 [0x48, 0x89, 0xe7]⟩

private theorem code_loaded : entryImage.code.all (VM.CodeByteLoaded image) = true := by decide +kernel

/-- PID 1 executes MOV RDI,RSP from the first three bytes of the executable
mapping. The loader memory theorem reads those bytes without materializing the
unrelated crypto images. -/
theorem first_instruction (arg : Loader.Input) (config : Loader.Launch) (choice : Loader.Choice) :
    ∃ t, Engine.step P (Loader.build P image arg config choice pid1 none) (.run {}) = .next t [] := by
  let s := Loader.build P image arg config choice pid1 none
  have hc := VM.codeInSpace_of_build (img := entryImage) P image arg config choice pid1
    (by decide) (List.all_eq_true.mp code_loaded)
  have selected := VM.build_current image arg config choice pid1 none
  obtain ⟨task, lookup, user, space, _⟩ := VM.build_task image arg config choice pid1 none
  have present : (s.external.space? task.space).isSome = true := by
    rw [space]
    exact Option.isSome_iff_exists.mpr ⟨_, hc.choose_spec.1⟩
  obtain ⟨ref, href, _⟩ := userExecution?_of selected lookup user present
  have rip : s.RIP = 0x400000 :=
    (VM.build_RIP image arg config choice pid1 none).trans (LinuxLemmas.ofNat_entryPoint_none image choice)
  have code : CodeIn (codeRange s.RIP [0x48, 0x89, 0xe7]) s := by
    rw [rip]
    exact VM.codeIn_of_space selected lookup space hc
  let inputs : StepInputs := {}
  have ready : ReadyToStepAt inputs.tsc inputs.pageFaultPresent s := by
    simpa only [VM.install_capture] using
      (VM.ready_install' (tsc := inputs.tsc) (pageFaultPresent := inputs.pageFaultPresent)
        (VM.build_ready image arg config choice pid1 none)
        (VM.build_processorReady image arg config choice pid1 none)
        (VM.build_CPL image arg config choice pid1 none))
  obtain ⟨next, step, _⟩ := engineStep_of_stepEffect_legacy0 s pid1 ref inputs href ready
    [0x48] 0x89 [0xe7] (by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact Or.inl (by unfold RexPrefix; decide))
    (legacyOpcode_of_check _ (by decide)) (by decide) (by decide)
    (StepEffectAt.of_model (mov_r64_r64_effect_step s.RIP 0x48 0xe7 (by decide) (by decide)) _ _)
    code rfl
  exact ⟨next, step⟩

end ProvableZdr.Gate.Qemu
