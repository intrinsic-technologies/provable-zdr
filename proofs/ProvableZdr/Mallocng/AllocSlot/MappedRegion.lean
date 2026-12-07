import ProvableZdr.Mallocng.AllocSlot.GroupMmap
import ProvableZdr.Mallocng.AllocMeta.PathMmap

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)
open ProvableZdr.Llama2c.Basic.Space (Outside)

def groupRegion (base addr : BitVec 64) (pages : Nat) : Region :=
  ⟨base,pages*4096,.mmap,.group addr⟩

/-- Unmapped space for a successful anonymous mapping, with both task limits
supplied by the kernel placement decision. -/
structure GroupPlacement (m : KernelData) (base : BitVec 64) (pages : Nat) : Prop where
  aligned : base.toNat % 4096=0
  floor : BackingStore.pageSize≤base.toNat
  positive : 0<pages
  ceiling : base.toNat+pages*4096≤AddressSpace.userAddressLimit
  unmapped : (Memory.space m).Unmapped (base.toNat/4096) pages

theorem GroupPlacement.inside {m b p} (h : GroupPlacement m b p) (x : Nat) :
    (¬Outside (b.toNat/4096) p x) ↔ b.toNat≤x ∧ x<b.toNat+p*4096 := by
  have al := h.aligned
  unfold Outside BackingStore.pageSize
  omega

theorem GroupPlacement.outsideMapped {m b p} (h : GroupPlacement m b p) {x : Nat}
    (mapped : (Memory.space m).mappingAt? x≠none) : Outside (b.toNat/4096) p x := by
  cases mp : (Memory.space m).mappingAt? x with
  | none => exact False.elim (mapped mp)
  | some mp' => exact ProvableZdr.Llama2c.Musl.Mman.outside_of_unmapped h.unmapped mp

theorem GroupPlacement.unmappedAt {m b p} (h : GroupPlacement m b p) {i : Nat} (hi : i<p*4096) :
    (Memory.space m).mappingAt? (b.toNat+i)=none := by
  apply Classical.byContradiction
  intro bad
  exact ((h.inside _).mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩) (h.outsideMapped bad)

theorem GroupPlacement.apart {m b p a n} (h : GroupPlacement m b p) (nPos : 0<n)
    (maps : ∀ i<n,(Memory.space m).mappingAt? (a.toNat+i)≠none) : NumDisjoint (a,n) (b,p*4096) :=
  AM.disjoint_of_unmapped maps (fun _ => h.unmappedAt) nPos (Nat.mul_pos h.positive (by decide))

/-- Appending a newly mapped, writable group preserves all geometric heap
facts. The mapping can lie anywhere above page zero, including below the image. -/
theorem GroupPlacement.append_wf {E H m b p} (place : GroupPlacement m b p) (inv : HeapInv E m H)
    (addr : BitVec 64) (codeM : ∀ a∈E.code,(Memory.space m).mappingAt? a.1.toNat≠none) :
    HeapWF E {H with regions:=H.regions++[groupRegion b addr p]} := by
  let r := groupRegion b addr p
  have disj (x : Region) (hx : x∈H.regions) : NumDisjoint x.range r.range := by
    apply place.apart (inv.1.regionsPos _ hx)
    intro i hi
    obtain ⟨mp,hmp,_,_⟩ := inv.2.2.regionsAnon _ hx (x.base.toNat+i) (by omega) (by omega)
    rw [hmp]; exact Option.some_ne_none _
  have pair := (List.pairwise_append.mpr ⟨inv.1.regionsDisjoint,List.pairwise_singleton _ _,fun x hx y hy => (List.mem_singleton.mp hy) ▸ disj x hx⟩)
  apply inv.1.addRegions (N:=[r]) pair
  all_goals intro x hx; obtain rfl := List.mem_singleton.mp hx
  · exact place.ceiling
  · intro k hk
    exact (place.apart (inv.2.2.foreignMapped k hk).1 (inv.2.2.foreignMapped k hk).2).symm
  · intro k hk inside
    exact ((place.inside _).mpr inside) (place.outsideMapped (codeM k hk))
  · exact (place.apart (by decide) (AM.mapped_of_readable inv.2.1.ctxRW.1)).symm
  · intro f hf
    have field : f∈H.fields := by
      unfold HeapState.fields
      simp only [List.mem_append] at hf ⊢
      rcases hf with h|h <;> simp only [h,true_or,or_true]
    exact (place.apart (AM.static_width_pos _ hf) (AM.mapped_of_readable (inv.2.1.fields f field).1)).symm
  · exact Nat.mul_pos place.positive (by decide)
  · exact place.floor

/-- The charged writable-page count for this region is exactly the page
count requested from the kernel. This remains charged after a later release. -/
theorem groupRegion_charge (H : HeapState) (b addr : BitVec 64) (p : Nat) :
    ({H with regions:=H.regions++[groupRegion b addr p]} : HeapState).dataPages=H.dataPages+p := by
  simp only [HeapState.dataPages,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,groupRegion,Region.dataPages]
  omega

end ProvableZdr.Mallocng.AllocSlot
