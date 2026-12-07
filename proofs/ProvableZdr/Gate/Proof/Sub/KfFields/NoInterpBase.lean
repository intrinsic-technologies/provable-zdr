import ProvableZdr.Gate.Proof.Sub.KfFields.NoInterpKernel
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.ProcessMemory

/-! # No interpreter through the kernel frames

`NoInterp` through the frames of the shared kernel-step summary: stack growth (`Grows`), the
store edits of a kernel write (`StoreEdits`), the first run of a forked task (`Start`), the image
of a static executable, network events and the release of a departed task. The one-step proofs
(`NoInterp*.lean`) follow the `SpaceValid*` ones. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Interp
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

theorem grows_valid {k u : KernelData} (growth : Grows k u) (old : NoInterp k) : NoInterp u :=
  growth.induct_state old fun _ id start count region _ prior => prior.grow id start count _ _

theorem stores_valid {k u : KernelData} (edits : StoreEdits k u) (old : NoInterp k) : NoInterp u := by
  induction edits with
  | refl => exact old
  | page copied => exact old.copyFilePage copied
  | backing => exact old.of_spaces rfl
  | trans _ _ a b => exact b (a old)

theorem start_valid {k u : KernelData} (frame : KernelFrame.Start k u) (old : NoInterp k) : NoInterp u := by
  obtain ⟨v, growth, edits⟩ := frame
  exact stores_valid edits (grows_valid growth old)

/-! ### The image the loader builds -/

/-- The image `execve` and the boot loader build for a static executable records no
interpreter: `Loader.Layout.image` sets the field from its interpreter argument. -/
theorem image_clean (l : Loader.Layout) (executable input choice backing file) :
    Clean (l.image executable input choice backing file none).space :=
  rfl

theorem valid_network {p s u sock event es} (old : NoInterp s.external)
    (step : Engine.step p s (.network sock event) = .next u es) : NoInterp u.external := by
  obtain ⟨_, spaces, _⟩ := network_child_tables step
  exact old.of_spaces spaces

/-- Releasing a departed task removes spaces and changes no other. -/
theorem exitRelease_valid {k u : KernelData} {tid task work} (release : ExitRelease k u tid task work)
    (old : NoInterp k) : NoInterp u := by
  obtain ⟨v, base, _, growth, baseEq, _, kept, _⟩ := release
  have src := grows_valid growth old
  have atBase : NoInterp base := by
    subst base
    exact src.of_spaces rfl
  intro sid sp space
  exact atBase sid sp (kept.origin sid sp space)

theorem release_step_valid {s u answers tid r es task work}
    (mi : MachineInv s) (old : NoInterp s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (stage : work.stage = .release)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : NoInterp u.external := by
  obtain ⟨out, frame⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
  rw [completed_exit out done_]
  exact exitRelease_valid frame old

end ProvableZdr.Gate.Proof.Sub.KfFields.Interp
