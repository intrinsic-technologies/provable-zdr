import LinuxUserProofs.VM.LoadChunks
import LinuxUserProofs.VM.Launch
import ProvableZdr.Gate.Contracts.Boot.Image
import ProvableZdr.Gate.Img.Link

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86.UserProcess
open X86Proofs (CodeIn)

/-- The ELF reader maps the entire generated gate text and enters at its first byte. -/
theorem gate_code_loaded : VM.CodeLoaded gateElf Img.code = true ∧
    VM.EntryOf gateElf 0x400000 = true := by
  apply VM.loaded_of_sections (sections := Img.sections)
  unfold VM.SectionsLoaded
  rw [Qemu.read_image]
  decide +kernel

/-- Fetch and execution premises in the actual PID-1 address space at boot. -/
structure BootMachine (img : X86Proofs.VM.Image KernelData) (s : KernelState) : Prop where
  space : VM.CodeInSpace img s.external ⟨0⟩
  code : CodeIn img.code s
  user : ∃ ref, s.external.userExecution? pid1 = some ref ∧ ref.task.space = ⟨0⟩
  entry : s.RIP = 0x400000
  ready : ∀ inputs : StepInputs, ReadyToStepAt inputs.tsc inputs.pageFaultPresent s

private theorem build_machine {img : X86Proofs.VM.Image KernelData} (hc : img.code = Img.code)
    (arg : Loader.Input) (config : Loader.Launch) (choice : Loader.Choice) :
    BootMachine img (Loader.build P Qemu.image arg config choice pid1) := by
  have verified := gate_code_loaded.1
  unfold VM.CodeLoaded at verified
  rw [Qemu.read_image, ← hc] at verified
  have mapped := VM.codeInSpace_of_build (img := img) P Qemu.image arg config choice pid1
    (by decide) (List.all_eq_true.mp (Bool.and_eq_true_iff.mp verified).2)
  have selected := VM.build_current Qemu.image arg config choice pid1 none
  obtain ⟨task, lookup, user, sid, _⟩ := VM.build_task Qemu.image arg config choice pid1 none
  obtain ⟨ref, href, same⟩ := userExecution?_of selected lookup user (by
    rw [sid]
    exact Option.isSome_iff_exists.mpr ⟨_, mapped.choose_spec.1⟩)
  refine ⟨mapped, VM.codeIn_of_space selected lookup sid mapped,
    ⟨ref, href, same ▸ sid⟩, VM.build_RIP Qemu.image arg config choice pid1 none, ?_⟩
  intro inputs
  simpa only [VM.install_capture] using
    (VM.ready_install' (tsc := inputs.tsc) (pageFaultPresent := inputs.pageFaultPresent)
      (VM.build_ready Qemu.image arg config choice pid1 none)
      (VM.build_processorReady Qemu.image arg config choice pid1 none)
      (VM.build_CPL Qemu.image arg config choice pid1 none))

private theorem loaded_machine {img : X86Proofs.VM.Image KernelData} (hc : img.code = Img.code)
    {arg config choice s} (h : Loader.load P Qemu.image arg config choice pid1 = .ok s) :
    BootMachine img s := by
  rw [VM.load_ok_eq_build h Qemu.image_static]
  exact build_machine hc arg config choice

/-- Instantiate with `Img.image` and `rfl`. This holds for every successful frozen boot. -/
theorem boot_machine {img : X86Proofs.VM.Image KernelData} (hc : img.code = Img.code)
    {b s} (loaded : sBoot installed gateElf b = some s) : BootMachine img s := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact loaded_machine hc (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded))

end ProvableZdr.Gate.Proof
