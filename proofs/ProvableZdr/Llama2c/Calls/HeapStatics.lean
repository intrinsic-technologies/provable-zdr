import ProvableZdr.Mallocng.MemOps
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Llama2c.Calls.HeapStatics
open X86 X86Proofs LinuxUser LinuxUserProofs
open Mallocng

/-- Every frozen allocator table and global, and the whole malloc context,
    end below the first page after the image. -/
theorem staticEnd : ctxAddr.toNat+ctxSize≤0x419000 ∧
    ∀ f∈rodataFields++globalFields, f.addr.toNat+f.width≤0x419000 := by
  have checked : (rodataFields++globalFields).all (fun f => decide (f.addr.toNat+f.width≤0x419000))=true := by
    decide +kernel
  exact ⟨by decide,fun f hf => of_decide_eq_true ((List.all_eq_true.mp checked) f hf)⟩

/-- A caller write above the image, apart from every heap region, misses
    the fields of every existing meta, group, occupied slot and reservation. -/
theorem fieldApart {E H} {w : Range} (layout : HeapLayout E H) (high : 0x419000≤w.1.toNat)
    (apart : ∀ r∈H.regions, NumDisjoint r.range w) {f : Field} (member : f∈H.fields) :
    NumDisjoint f.range w := by
  have restrict {r : Range} (inside : Within f.range r) (sep : NumDisjoint r w) :=
    Mallocng.NumDisjoint.within inside (show Within w w from ⟨Nat.le_refl _,Nat.le_refl _⟩) sep
  have structure_ {addr : BitVec 64} (issued : addr∈H.metaAddrs++H.freeAddrs)
      (field : Within f.range (addr,metaBytes)) : NumDisjoint f.range w := by
    obtain ⟨r,hr,_,region,_⟩ := layout.struct_within issued
    exact restrict ⟨Nat.le_trans region.1 field.1,Nat.le_trans field.2 region.2⟩ (apart r hr)
  unfold HeapState.fields at member
  simp only [List.mem_append] at member
  rcases member with (((((((ro|global_)|ctx)|area)|meta_)|free)|group)|slot)|tail_
  · exact Or.inl (Nat.le_trans (staticEnd.2 f (List.mem_append_left _ ro)) high)
  · exact Or.inl (Nat.le_trans (staticEnd.2 f (List.mem_append_right _ global_)) high)
  · exact restrict (ctxField_within ctx) (Or.inl (Nat.le_trans staticEnd.1 high))
  · obtain ⟨addr,h,rfl⟩ := List.mem_map.mp area
    obtain ⟨prov,inside⟩ := layout.areaRegion addr h
    exact Mallocng.NumDisjoint.within (show Within (addr,8) (addr,4096) from ⟨Nat.le_refl _,by change addr.toNat+8≤addr.toNat+4096; omega⟩)
      (show Within w w from ⟨Nat.le_refl _,Nat.le_refl _⟩) (apart ⟨addr,4096,prov,.metaArea⟩ inside)
  · obtain ⟨g,h,element⟩ := List.mem_flatMap.mp meta_
    have live : g.addr∈H.metaAddrs++H.freeAddrs := List.mem_append_left _ (List.mem_map_of_mem h)
    exact structure_ live (metaField_within (layout.struct_low live) element)
  · obtain ⟨g,h,element⟩ := List.mem_flatMap.mp free
    have live : g.addr∈H.metaAddrs++H.freeAddrs := List.mem_append_right _ (List.mem_map_of_mem h)
    exact structure_ live (freeField_within (layout.struct_low live) element)
  all_goals
    have zone : f∈H.groupZoneFields := by
      unfold HeapState.groupZoneFields; simp only [List.mem_append]
      first | exact .inl (.inl ‹_›) | exact .inl (.inr ‹_›) | exact .inr ‹_›
    obtain ⟨r,hr,_,low,top⟩ := layout.groupZone f zone
    exact restrict (r:=r.range) ⟨low,top⟩ (apart r hr)

/-- Preserve the heap and its kernel requirements across ordinary caller
    stores on the stack or in live allocator payloads. -/
theorem preserve {E m n H W} (inv : HeapInv E m H) (sys : HeapSys m) (inj : AllInjective m)
    (frame : KeptBytes m n W) (safe : ∀ w∈W, w.1.toNat+w.2≤Memory.userLimit ∧
      ((0x419000≤w.1.toNat ∧ ∀ r∈H.regions, NumDisjoint r.range w) ∨
        ∃ a∈H.allocs, Within w a)) : HeapInv E n H ∧ HeapSys n := by
  refine ⟨⟨inv.1,inv.2.1.frame inj frame ?_,inv.2.2.of_kept frame⟩,sys.of_kept frame⟩
  intro w hw
  obtain ⟨low,which⟩ := safe w hw
  refine ⟨low,fun f hf => ?_⟩
  rcases which with ⟨high,apart⟩|⟨a,ha,inside⟩
  · exact fieldApart inv.1.layout high apart hf
  · exact Mallocng.NumDisjoint.within (show Within f.range f.range from ⟨Nat.le_refl _,Nat.le_refl _⟩) inside
      ((inv.1.allocsApart a ha f hf).symm)

end ProvableZdr.Llama2c.Calls.HeapStatics
