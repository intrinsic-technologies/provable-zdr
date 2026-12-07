import ProvableZdr.Mallocng.Launch
import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Linux.LoaderState
import LinuxUserProofs.Memory.Regions
import LinuxUserProofs.VM.LoadFiles
import LinuxUserProofs.VM.LoadStack

/-!
# The heap's system facts at launch

`heapSys_atLaunch`: the state the loader builds for `runq` has `HeapSys`: the task ready for
calls (quiet, no KVM object, no signal handler), its address space's regions nonempty and
ordered (`RegionsOk`), every mapped and every file page allocated (`Space.Allocated`), no writable
mapping on a file page (`Space.FilesApart`), and its process present.

The regions and the allocation follow by induction over the loader's fresh mappings
(`image_fresh`: the stack, then each segment's file pages and bss): each is an
`AddressSpace.mapPages` of pages freshly allocated at the backing store's `nextPage`.
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Loader LinuxUserProofs LinuxUserProofs.VM
open LinuxUserPrelude (readExecutable LoadedWith)

/-! ## Properties every fresh mapping keeps -/

/-- A property of loader images that every fresh mapping keeps holds after the segments. -/
theorem fold_fresh (Q : Loader.Image → Prop)
    (fresh : ∀ img start pages perm runs kind gd, Q img → Q (mapFresh img start pages perm runs kind gd))
    (program : Executable) (segments : List LoadSegment) (img : Loader.Image) (h : Q img) :
    Q (segments.foldl (mapSegment program) img) := by
  induction segments generalizing img with
  | nil => exact h
  | cons seg rest ih =>
    rw [List.foldl_cons]
    apply ih
    have hf : Q (mapFile program img seg) := by
      rw [mapFile_eq]
      split
      · exact fresh _ _ _ _ _ _ _ h
      · exact h
    unfold mapSegment mapBss
    split
    · exact fresh _ _ _ _ _ _ _ hf
    · exact hf

/-- **A property of loader images** that holds with no mapping, that every fresh mapping keeps and
that does not read the break, holds of the loader's image. -/
theorem image_fresh (Q : Loader.Image → Prop)
    (fresh : ∀ img start pages perm runs kind gd, Q img → Q (mapFresh img start pages perm runs kind gd))
    (top : ∀ img : Loader.Image, ∀ pb ex ip idb, Q img →
      Q { img with space := { img.space with
        programBreak := pb, executable := ex, interpreter := ip, imageDataBytes := idb } })
    (base : ∀ b : BackingStore, Q { backing := b })
    (program : Executable) (input : Input) (launch : Launch) (choice : Choice) :
    Q (Loader.image program input launch choice none) := by
  rw [image_eq_stack]
  apply top
  have h := fold_fresh Q fresh program (program.loads.map fun segment => segment.shift (bias program choice))
    (stackImage program input launch choice) (by unfold stackImage; exact fresh _ _ _ _ _ _ _ (base _))
  simpa only [List.foldl_map] using h

/-- The image's regions are nonempty and ordered. -/
theorem image_regionsOk (program : Executable) (input : Input) (launch : Launch) (choice : Choice) :
    ProvableZdr.Llama2c.Basic.Space.RegionsOk (Loader.image program input launch choice none).space :=
  image_fresh (fun img => ProvableZdr.Llama2c.Basic.Space.RegionsOk img.space)
    (fun img start pages perm runs kind gd h => by
      rw [mapFresh_space]
      exact ⟨LinuxUserProofs.Memory.Regions.mapPages_regions_positive _ _ _ _ _ _ h.1 h.2 gd,
        LinuxUserProofs.Memory.Regions.mapPages_regions_ordered _ _ _ _ _ _ h.1 h.2 gd⟩)
    (fun _ _ _ _ _ h => h)
    (fun _ => ⟨fun _ he => (List.not_mem_nil he).elim, List.Pairwise.nil⟩)
    program input launch choice

/-! ## The launched state -/

variable {s : KernelState} {tid : Tid} {input : Input} {launch : Loader.Launch}

/-- `runq` has no `PT_INTERP` (`Img.entryOf`), so the loader opens no interpreter for it. -/
private theorem noInterp {p : Executable} (read : readExecutable Llama2c.Img.elfBytes = .ok p) :
    p.interpreterHeader = none := by
  have entry := Llama2c.Img.entryOf
  simp only [EntryOf, read, Bool.and_eq_true] at entry
  exact Option.isNone_iff_eq_none.mp entry.1.2

/-- The launched state's regions are nonempty and ordered. -/
theorem spaceAtLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    ∃ sp, s.external.currentSpace? = some sp ∧ ProvableZdr.Llama2c.Basic.Space.RegionsOk sp := by
  obtain ⟨p, choice, read, -, loaded⟩ := h
  rw [load_ok_eq_build loaded (noInterp read)]
  exact ⟨_, Linux.build_currentSpace p input launch choice tid, image_regionsOk p input launch choice⟩

/-- The launched state's mapped pages and file pages are allocated. -/
theorem allocatedAtLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    ProvableZdr.Llama2c.Basic.Space.Allocated s.external := by
  obtain ⟨p, choice, read, -, loaded⟩ := h
  have inherited := inherited_pages_allocated_of_load loaded
  rw [load_ok_eq_build loaded (noInterp read)]
  have same : Memory.space (Loader.build Spec.P p input launch choice tid none).external =
      (Loader.image p input launch choice none).space := by
    simp only [Memory.space, Linux.build_currentSpace, Option.getD_some]
  have hb : (Loader.build Spec.P p input launch choice tid none).external.backing =
      (Loader.image p input launch choice none).backing := rfl
  have hfs : (Loader.build Spec.P p input launch choice tid none).external.fileSystem =
      launch.inherited.fileSystem := rfl
  refine ⟨fun pg hp => ?_, fun x pg off hl => ?_⟩
  · rw [hfs] at hp
    rw [hb]
    have := List.all_eq_true.mp inherited pg hp
    simp only [BackingStore.allocated, decide_eq_true_eq] at this
    exact Nat.lt_of_lt_of_le this (image_inherited_backing p input launch choice).1
  · rw [same, location_eq_backingPage] at hl
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨d, hd, hdb⟩ := backingPage_page hq
    rw [Std.TreeMap.get?_eq_getElem?] at hd
    simp only [Prod.mk.injEq] at he
    rw [hb, ← he.1]
    exact image_backing_allocated p input launch choice _ q (by rw [hd]; exact hdb)

/-- No writable mapping of the launched state is on a file page (as `Safety.filesApart`,
from the loader alone). -/
theorem filesApartAtLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    ProvableZdr.Llama2c.Basic.Space.FilesApart s.external := by
  obtain ⟨p, choice, read, -, loaded⟩ := h
  have inherited := inherited_pages_allocated_of_load loaded
  obtain ⟨_, hs⟩ := load_ok loaded (noInterp read)
  subst hs
  intro x m bp mapped _ points belongs
  have same : Memory.space (Loader.build Spec.P p input launch choice tid none).external =
      (Loader.image p input launch choice none).space := by
    simp only [Memory.space, Linux.build_currentSpace, Option.getD_some]
  rw [same] at mapped
  have hbp : backingPage (Loader.image p input launch choice none).space x = some bp := by
    unfold backingPage
    rw [mapped]
    simpa only [Option.bind_some] using points
  obtain ⟨d, hd, ref⟩ := backingPage_page (space := (Loader.image p input launch choice none).space)
    (address := x) hbp
  rw [Std.TreeMap.get?_eq_getElem?] at hd
  have before := List.all_eq_true.mp inherited bp belongs
  exact (image_inherited_backing p input launch choice).2 _ bp (of_decide_eq_true before)
    (by rw [hd]; exact ref)

/-- The launched task is ready for calls: quiet, no KVM object, no signal handler. -/
theorem callsReadyAtLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    Musl.CallsReady s.external := by
  have kvm := noKvm_of_loadedWith h
  obtain ⟨-, -, quiet, -⟩ := launchFile_task h
  obtain ⟨p, choice, read, -, loaded⟩ := h
  refine ⟨quiet.current, kvm, ?_⟩
  · rw [load_ok_eq_build loaded (noInterp read)]
    rintro t a ⟨task, process, signal, htask, hproc, hdfl, hign, -⟩
    have ht := build_only p input launch choice tid none t task htask
    subst ht
    obtain ⟨task', htask', -, -, hp, -⟩ := build_task p input launch choice t none
    rw [htask'] at htask; cases htask
    rw [hp] at hproc
    unfold KernelData.process? at hproc
    rw [Linux.build_processes, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self] at hproc
    cases hproc
    rcases Linux.afterExec_handler launch.keptLimits launch.inherited.ignoredSignals signal with h | h
    · exact hdfl h
    · exact hign h

/-- The launched task's process is present. -/
theorem processAtLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    ∃ proc, s.external.currentProcess? = some proc := by
  obtain ⟨p, choice, read, -, loaded⟩ := h
  rw [load_ok_eq_build loaded (noInterp read)]
  obtain ⟨task, htask, -, -, hp, -⟩ := build_task p input launch choice tid none
  simp only [KernelData.currentProcess?, KernelData.currentTask?, build_current, Option.bind_some,
    htask, hp]
  unfold KernelData.process?
  rw [Linux.build_processes, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
  exact ⟨_, rfl⟩

/-- execve installs one address-space key, the one selected by the new task.
This supplies the key-level premise of `HeapPost.spaceDomain`. -/
theorem spaceDomainAtLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid)
    {t : Task} (cur : s.external.currentTask? = some t) {sid : AddressSpaceId} {sp : AddressSpace}
    (found : s.external.space? sid = some sp) : sid = t.space := by
  obtain ⟨program, choice, read, _, loaded⟩ := h
  rw [load_ok_eq_build loaded (noInterp read)] at cur found
  obtain ⟨task, taskFound, _, id, _⟩ := build_task program input launch choice tid none
  have now : (Loader.build Spec.P program input launch choice tid none).external.currentTask? = some task := by
    simp [KernelData.currentTask?, build_current, taskFound]
  obtain rfl := Option.some.inj (now.symm.trans cur)
  rw [id]
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩
    (Loader.image program input launch choice none).space).get? sid = some sp at found
  cases sid with
  | mk n =>
    cases n with
    | zero => rfl
    | succ n => contradiction

/-- **The heap's system facts at launch.** -/
theorem heapSys_atLaunch (h : LoadedWith Spec.P Llama2c.Img.elfBytes input launch s tid) :
    HeapSys s.external :=
  ⟨callsReadyAtLaunch h, spaceAtLaunch h, allocatedAtLaunch h, filesApartAtLaunch h,
    processAtLaunch h⟩

end ProvableZdr.Mallocng
