import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkCopyAt
import ProvableZdr.Gate.Contracts.CallSetup.ForkSeparation

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The newly installed child has no PTE naming the backing of any resident
parent mapping, including the parent's read-only ELF pages. -/
theorem fork_child_omits_parent_page {h s w u es answers tid args sp addr m pb}
    (inv : Invariant installed h s w) (mi : MachineInv s) (valid : ParentBssValid s.external)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (child : 1 < tid.val) (vm : s.external.space? ⟨0⟩ = some sp)
    (mapped : sp.mappingAt? addr = some m) (back : m.backing = some pb) :
    ∀ t, u.external.task? tid = some t → SpaceOmits u.external t.space pb := by
  obtain ⟨parent, source, born, present, parentVm, bornRow, childVm, _⟩ := fork_storage inv mi step seen child
  rw [valid.pid1Space _ present, vm] at parentVm
  cases parentVm
  unfold AddressSpace.mappingAt? AddressSpace.mapping? at mapped
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at mapped
  obtain ⟨data, resident, ⟨start, region⟩, regionAt, rfl⟩ := mapped
  have found := (LinuxUserProofs.Memory.Regions.region?_eq_some _ _ _ regionAt).1
  have kind := (valid.forkRegions sp vm start region (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)).1
  intro t row childSp lookup
  cases Option.some.inj (bornRow.symm.trans row)
  cases Option.some.inj (childVm.symm.trans lookup)
  exact CallSetup.fork_excludes_private_parent_page inv.endpoint.refined.machine vm regionAt kind resident back

end ProvableZdr.Gate.Proof.KernelFrame
