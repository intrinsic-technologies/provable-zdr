import ProvableZdr.Mallocng.AllocSlot.PublishedWF
import ProvableZdr.Mallocng.NtfNested

namespace ProvableZdr.Mallocng.AllocSlot
open X86 X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint)

/-- A newly appended anonymous mapping is disjoint from all previous
allocator objects. This also covers zero-length live buffers using their
enclosing old group region. -/
theorem GroupApart.newMapping {E H g r} (old : HeapWF E H) (now : HeapWF E {H with regions:=H.regions++[r]})
    (within : Within g.extent r.range) : GroupApart {H with regions:=H.regions++[r]} g := by
  have freshRegion : ∀ oldR∈H.regions,NumDisjoint oldR.range r.range :=
    fun x hx => (List.pairwise_append.mp now.regionsDisjoint).2.2 x hx r List.mem_cons_self
  have hr : r∈H.regions++[r] := List.mem_append_right _ List.mem_cons_self
  have head : Within (g.group,9) r.range := Within.trans
    (show Within (g.group,9) g.extent from ⟨Nat.le_refl _,by dsimp only [Meta.extent]; omega⟩) within
  constructor
  · intro f hf
    rcases old.layout.field_zone hf with static|ctx|⟨t,ht,part⟩
    · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ head (now.staticApart _ hr _ static).symm
    · exact NumDisjoint.within ctx head (now.regionsCtx _ hr).symm
    · exact NumDisjoint.within part head (freshRegion t ht)
  · intro a ha
    obtain ⟨t,ht,_,l,h⟩ := old.allocsGroup a ha
    exact NumDisjoint.within (show Within a t.range from ⟨l,h⟩) within (freshRegion t ht)
  · intro x hx
    obtain ⟨t,ht,_,part⟩ := HasBacking.of_member old hx
    have outer : Within (x.group,8) x.extent := ⟨Nat.le_refl _,by dsimp only [Meta.extent]; omega⟩
    exact NumDisjoint.within (Within.trans outer part) within (freshRegion t ht)

end ProvableZdr.Mallocng.AllocSlot
