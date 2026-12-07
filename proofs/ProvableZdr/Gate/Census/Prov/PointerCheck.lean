import ProvableZdr.Gate.Census.Prov.PointerColumns
import ProvableZdr.Gate.Census.Prov.Check
import ProvableZdr.Gate.Proof.WriteCensus.All

namespace ProvableZdr.Gate.Proof.Census.Prov
open WriteCensus

private def measuredRows : List (Nat × WriteKind) :=
  WriteCensus.All.allEntries.filterMap fun (pc,kind) =>
    if (pointerStoreAt pc.toNat).isSome then some (pc.toNat,kind) else none

private def requestedRows := pointerStorePCs.filterMap fun pc => (pointerStoreAt pc).map (pc,·.kind)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem measuredPointerKinds : ∀ row ∈ requestedRows, row ∈ measuredRows := by decide +kernel

/-- Each requested pointer-store PC carries the WRITE census's exact footprint. -/
theorem pointerStore_measured {pc site} (listed : pc ∈ pointerStorePCs) (found : pointerStoreAt pc = some site) :
    ∃ p ∈ WriteCensus.All.allEntries, p.1.toNat = pc ∧ p.2 = site.kind := by
  have hit : (pc,site.kind) ∈ requestedRows := List.mem_filterMap.mpr ⟨pc,listed,by simp [found]⟩
  obtain ⟨⟨address,kind⟩,mem,row⟩ := List.mem_filterMap.mp (measuredPointerKinds _ hit)
  dsimp only at row
  split at row
  · obtain ⟨ip,extent⟩ := Prod.mk.inj (Option.some.inj row)
    exact ⟨_,mem,ip,extent⟩
  · contradiction

end ProvableZdr.Gate.Proof.Census.Prov
