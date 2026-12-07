import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidKernel
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Start
import ProvableZdr.Gate.Proof.Machine.ProcessMemory

/-! # Valid address spaces through the kernel frames

`SpacesValid` through the frames of the shared kernel-step summary: stack growth (`Grows`), the
store edits of a kernel write (`StoreEdits`), the first run of a forked task (`Start`), the boot
image, network events and the release of a departed task. The one-step proofs
(`SpaceValid*.lean`) follow the `SpacesOwned*` ones, which follow the `ModelOwned*` ones. -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

theorem Good.of_same {a b : AddressSpace} (h : Good a) (regions : b.regions = a.regions)
    (pages : b.pages = a.pages) : Good b :=
  h.of_view_eq (h.ordered.of_regions regions) pages (view_congr regions)

theorem grows_valid {k u : KernelData} (growth : Grows k u) (old : SpacesValid k) : SpacesValid u :=
  growth.induct_state old fun _ id start count region _ prior => prior.grow id start count _ _

theorem stores_valid {k u : KernelData} (edits : StoreEdits k u) (old : SpacesValid k) : SpacesValid u := by
  induction edits with
  | refl => exact old
  | page copied => exact old.copyFilePage copied
  | backing => exact old.of_spaces rfl
  | trans _ _ a b => exact b (a old)

theorem start_valid {k u : KernelData} (frame : KernelFrame.Start k u) (old : SpacesValid k) : SpacesValid u := by
  obtain ⟨v, growth, edits⟩ := frame
  exact stores_valid edits (grows_valid growth old)

/-! ### The image the loader builds -/

theorem image_mapFresh {s : Loader.Image} (h : Good s.space) (start pages : Nat) (permissions runs kind growsDown) :
    Good (Loader.mapFresh s start pages permissions runs kind growsDown).space :=
  h.mapPages ..

theorem image_mapFile {s : Loader.Image} (h : Good s.space) (executable segment) :
    Good (Loader.mapFile executable s segment).space := by
  unfold Loader.mapFile
  dsimp only
  split
  · exact image_mapFresh h ..
  · exact h

theorem image_mapBss {s : Loader.Image} (h : Good s.space) (segment) :
    Good (Loader.mapBss s segment).space := by
  unfold Loader.mapBss
  split
  · exact image_mapFresh h ..
  · exact h

theorem image_mapSegments (executable : Loader.Executable) (f : Loader.LoadSegment → Loader.LoadSegment)
    (segments : List Loader.LoadSegment) {s : Loader.Image} (h : Good s.space) :
    Good (segments.foldl (fun s segment => Loader.mapSegment executable s (f segment)) s).space := by
  induction segments generalizing s with
  | nil => exact h
  | cons segment rest ih => exact ih (image_mapBss (image_mapFile h executable (f segment)) (f segment))

/-- The image `execve` and the boot loader build: the empty space with fresh pages mapped. -/
theorem image_good (l : Loader.Layout) (executable input choice backing file interpreter) :
    Good (l.image executable input choice backing file interpreter).space := by
  unfold Loader.Layout.image
  dsimp only
  cases interpreter with
  | none =>
    exact Good.of_same (image_mapSegments executable _ executable.loads (image_mapFresh empty_good ..)) rfl rfl
  | some i =>
    exact Good.of_same (image_mapSegments i.elf _ i.elf.loads
      (image_mapSegments executable _ executable.loads (image_mapFresh empty_good ..))) rfl rfl

theorem valid_boot {b s} (loaded : sBoot installed gateElf b = some s) : SpacesValid s.external := by
  obtain ⟨arg, config, choice, _, initial, _⟩ := (Control.ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg config choice pid1 at initial
  rw [initial]
  intro sid sp row
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace).insert ⟨0⟩ _)[sid]? = some sp at row
  rw [Std.TreeMap.getElem?_insert] at row
  split at row
  · cases row
    exact image_good ..
  · contradiction

theorem valid_network {p s u sock event es} (old : SpacesValid s.external)
    (step : Engine.step p s (.network sock event) = .next u es) : SpacesValid u.external := by
  obtain ⟨_, spaces, _⟩ := network_child_tables step
  exact old.of_spaces spaces

/-- Releasing a departed task removes spaces and changes no other. -/
theorem exitRelease_valid {k u : KernelData} {tid task work} (release : ExitRelease k u tid task work)
    (old : SpacesValid k) : SpacesValid u := by
  obtain ⟨v, base, _, growth, baseEq, _, kept, _⟩ := release
  have src := grows_valid growth old
  have atBase : SpacesValid base := by
    subst base
    exact src.of_spaces rfl
  intro sid sp space
  exact atBase sid sp (kept.origin sid sp space)

theorem release_step_valid {s u answers tid r es task work}
    (mi : MachineInv s) (old : SpacesValid s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (stage : work.stage = .release)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : SpacesValid u.external := by
  obtain ⟨out, frame⟩ := exit_release_result mi.pid1.noKvm mi.sockets current found stage ran
  rw [completed_exit out done_]
  exact exitRelease_valid frame old

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid
