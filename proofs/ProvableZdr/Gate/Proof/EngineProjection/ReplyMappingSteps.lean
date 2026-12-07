import ProvableZdr.Gate.Proof.Machine.Extra.WaitPages
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Virtual mappings used by the parent's measured executable and writable-memory cut. -/
structure ParentImageMappings (s u : KernelState) : Prop where
  image : ∀ seg ∈ Qemu.image.loads, ∀ j < seg.memsz,
    (u.external.space? ⟨0⟩).bind (·.mappingAt? (seg.vaddr+j)) =
    (s.external.space? ⟨0⟩).bind (·.mappingAt? (seg.vaddr+j))
  anonymous : ∀ sp, u.external.space? ⟨0⟩ = some sp → ∀ a m, sp.mappingAt? a = some m →
    m.permissions.write = true → m.kind = .privateAnonymous

/-- A peer reply either edits another space or extends a stack at an actual retry boundary. -/
inductive ParentVmSteps (base : KernelData) : KernelData → Prop where
  | refl : ParentVmSteps base base
  | space {k u} : ParentVmSteps base k → u.space? ⟨0⟩ = k.space? ⟨0⟩ → ParentVmSteps base u
  | grow {k id first count stack} : ParentVmSteps base k → ValidGrowthTarget k id first count →
      k.mappingAt? ⟨id⟩ ((first+count)*BackingStore.pageSize) = some stack →
      ParentVmSteps base (StackGrowth.grow k ⟨id⟩ first count stack.permissions stack.kind)

namespace ParentVmSteps

theorem mapping {k u a m} (frame : ParentVmSteps k u) (was : k.mappingAt? ⟨0⟩ a = some m) :
    u.mappingAt? ⟨0⟩ a = some m := by
  induction frame with
  | refl => exact was
  | space _ eq prior => simpa only [KernelData.mappingAt?,eq] using prior
  | grow _ valid upper prior => exact valid.keeps_mapping upper prior

private abbrev safeWrites := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPages
  ProvableZdr.Gate.Proof.Extra.KernelStop.safeWrites)

theorem images {h s w u} (inv : Invariant installed h s w) (frame : ParentVmSteps s.external u.external) :
    ParentImageMappings s u := by
  have safe : ∀ {k v}, ParentVmSteps k v → safeWrites k → safeWrites v := by
    intro k v chain start
    induction chain with
    | refl => exact start
    | space _ eq prior => exact fun sp found => prior sp (eq.symm.trans found)
    | grow _ _ upper prior =>
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPages ProvableZdr.Gate.Proof.Extra.KernelStop.grow_safe)
        prior upper
  have before := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPages ProvableZdr.Gate.Proof.Extra.KernelStop.pages_of_anonymous)
    inv.endpoint.refined.machine.privateWrites.anonymous
  refine ⟨?_,fun sp space _ _ found writable =>
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitPages ProvableZdr.Gate.Proof.Extra.KernelStop.writes_of_pages)
      sp space (safe frame before) found writable⟩
  intro seg member j bound
  obtain ⟨sp,m,_,lookup,hit,_⟩ := inv.endpoint.refined.machine.images.segment member bound
  have old : s.external.mappingAt? ⟨0⟩ (seg.vaddr+j) = some m := by
    simpa only [KernelData.mappingAt?,lookup,Option.bind_some] using hit
  exact (frame.mapping old).trans old.symm

end ParentVmSteps

end ProvableZdr.Gate.Proof.EngineProjectionCases
