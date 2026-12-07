import ProvableZdr.Gate.Proof.CrossTaskFrame
import ProvableZdr.Gate.Proof.PageSeparation
import ProvableZdr.Gate.Proof.PrivateWrites

namespace ProvableZdr.Gate.Proof.Control
open Spec Spec.Gate LinuxUser LinuxUserProofs Loader

private theorem loadedFiles {arg cfg choice s}
    (h : Loader.load P Qemu.image arg cfg choice pid1 = .ok s) :
    ∀ p ∈ s.external.fileSystem.pages, p < s.external.backing.nextPage := by
    have inherited := VM.inherited_pages_allocated_of_load h
    rw [VM.load_ok_eq_build h Qemu.image_static]
    intro p mem
    have low : p < cfg.inherited.backing.nextPage :=
      of_decide_eq_true (List.all_eq_true.mp inherited p mem)
    exact Nat.lt_of_lt_of_le low (VM.image_inherited_backing Qemu.image arg cfg choice).1

/-- Every file page of the booted kernel lies below the allocation cursor. -/
theorem bootFilesAllocated {b s} (loaded : sBoot installed gateElf b = some s) :
    ∀ p ∈ s.external.fileSystem.pages, p < s.external.backing.nextPage := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact loadedFiles (LinuxLemmas.loadInit_ok (LinuxLemmas.loadInit_ok_of_some loaded))

end ProvableZdr.Gate.Proof.Control

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Writable private-anonymous parent mappings are absent from every other task, and already
allocated. -/
def peerOmit (k : KernelData) : Prop :=
  ∀ parent addr m pb,
    k.space? ⟨0⟩ = some parent → parent.mappingAt? addr = some m →
    m.kind = .privateAnonymous → m.permissions.write = true →
    m.backing = some pb → PeerPagesOmit k pb ∧ pb < k.backing.nextPage

/-- The peer-page field of the forward machine invariant: `peerOmit`, with the allocation bound
(`PageAlloc`) that keeps a page allocated later for PID 1 out of every other space. -/
def peerPages (k : KernelData) : Prop := peerOmit k ∧ PageAlloc k

/-- The backing of every resident parent mapping is below the current cursor. -/
theorem parent_page_below_cursor {h s w} (inv : Invariant installed h s w)
    {parent addr m pb}
    (space : s.external.space? ⟨0⟩ = some parent)
    (mapped : parent.mappingAt? addr = some m)
    (back : m.backing = some pb) :
    pb < s.external.backing.nextPage := by
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at mapped
  obtain ⟨d, data, ⟨start, r, _, rfl⟩⟩ := mapped
  apply (inv.endpoint.refined.machine.backingPages parent space).allocated
    (addr / BackingStore.pageSize) pb
  rw [Std.TreeMap.get?_eq_getElem?] at data
  rw [data]
  exact back

/-- Boot's sole address space has the same allocation bound. -/
theorem peerPages_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    peerPages s.external := by
  refine ⟨?_, ?_, ?_, Control.bootFilesAllocated loaded, ?_⟩
  · intro parent addr m pb space mapped kind write back
    have pages := Control.PrivateBacking.boot loaded parent space
    have low : pb < s.external.backing.nextPage := by
      unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at mapped
      obtain ⟨d, data, ⟨start, r, _, rfl⟩⟩ := mapped
      apply pages.allocated (addr / BackingStore.pageSize) pb
      rw [Std.TreeMap.get?_eq_getElem?] at data
      rw [data]
      exact back
    exact ⟨PeerPagesOmit.boot loaded pb, low⟩
  · intro parent space q p hit
    exact (Control.PrivateBacking.boot loaded parent space).allocated q p hit
  · intro tid t other found
    exact (other ((ProcessDomain.boot loaded).onlyTask _ _ found)).elim
  · rintro a pb ⟨sp, m, vm, lookup, back, _, write⟩
    exact (Control.PrivateWrites.boot loaded).disjoint sp vm a m pb lookup write back

/-- A step that keeps the task and space tables and the filesystem, and never lowers the
allocation cursor, keeps the field. -/
theorem peerPages_of_tables {k u : KernelData} (old : peerPages k)
    (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces)
    (files : u.fileSystem = k.fileSystem)
    (cursor : k.backing.nextPage ≤ u.backing.nextPage) : peerPages u := by
  refine ⟨?_, (old.2.step (.of_tables spaces files
    (fun _ t h => ⟨t, by simpa only [KernelData.task?, tasks] using h, rfl⟩) cursor))⟩
  intro parent addr m pb space mapped kind write back
  obtain ⟨peers, low⟩ := old.1 parent addr m pb
    (by simpa only [KernelData.space?, spaces] using space) mapped kind write back
  refine ⟨⟨fun tid t other found => ?_⟩, Nat.lt_of_lt_of_le low cursor⟩
  obtain ⟨nonzero, safe⟩ := peers.peer tid t other
    (by simpa only [KernelData.task?, tasks] using found)
  exact ⟨nonzero, fun sp seen => safe sp (by simpa only [KernelData.space?, spaces] using seen)⟩

/-- The field across a transition with a page frame. -/
theorem peerPages_step {k u : KernelData} (old : peerPages k) (step : PageStep k u) :
    peerPages u := by
  have frame := step old.2
  refine ⟨?_, old.2.step frame⟩
  intro parent addr m pb space mapped kind write back
  apply peerPagesOmit_of_frame _ old.2 frame (addr := addr)
    ⟨parent, m, space, mapped, back, kind, write⟩
  rintro a q ⟨sp, m', vm, lookup, back', kind', write'⟩
  exact (old.1 sp a m' q vm lookup kind' write' back').1

end ProvableZdr.Gate.Proof
