import ProvableZdr.Mallocng.Contracts
import ProvableZdr.Mallocng.AllocMeta.Slots

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes AllInjective)

/-- Data outside the metadata allocator's ownership. An outer recursive call can
still be holding an issued metadata slot that it has yet to publish. -/
inductive AmRange (H : HeapState) (w : Range) : Prop where
  | group {r : Region} {owner} : r ∈ H.regions → r.kind = .group owner → Within w r.range → AmRange H w
  | held {a} : H.Issued a → a ∉ H.metaAddrs ++ H.freeAddrs → Within w (a,metaBytes) → AmRange H w

/-- Every byte in a protected range retains its entry value. -/
def AmBytes (H : HeapState) (m z : KernelData) : Prop :=
  ∀ w, AmRange H w → ∀ i < w.2, memByte z (w.1 + BitVec.ofNat 64 i) = memByte m (w.1 + BitVec.ofNat 64 i)

namespace AmRange

variable {E : HeapEnv} {H : HeapState} {w : Range}

private theorem slotOfIssued {a} (h : H.Issued a) : AreaSlot H a := by
  obtain ⟨A,ha,k,hk,e,_⟩ := h
  exact ⟨A,ha,k,hk,e⟩

theorem region (wf : HeapWF E H) (h : AmRange H w) : ∃ r ∈ H.regions, Within w r.range := by
  cases h with
  | group hr _ sub => exact ⟨_,hr,sub⟩
  | held issued _ sub =>
    obtain ⟨r,hr,_,part,_⟩ := wf.layout.slot_region (slotOfIssued issued)
    exact ⟨r,hr,Nat.le_trans part.1 sub.1,Nat.le_trans sub.2 part.2⟩

theorem apartCtx (wf : HeapWF E H) (h : AmRange H w) : NumDisjoint w (ctxAddr,ctxSize) := by
  obtain ⟨r,hr,part⟩ := h.region wf
  exact NumDisjoint.within part ⟨Nat.le_refl _,Nat.le_refl _⟩ (wf.regionsCtx r hr)

theorem apartSlot (wf : HeapWF E H) (h : AmRange H w) {a : BitVec 64}
    (slot : AreaSlot H a) (distinct : ∀ b, H.Issued b → b ∉ H.metaAddrs ++ H.freeAddrs → b ≠ a) :
    NumDisjoint w (a,metaBytes) := by
  cases h with
  | group hr kind sub =>
    obtain ⟨r,hr',area,part,_⟩ := wf.layout.slot_region slot
    apply NumDisjoint.within sub part (wf.layout.regions_disjoint hr hr' ?_)
    rintro rfl
    rw [area] at kind
    cases kind
  | held issued unlisted sub =>
    exact NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩
      (wf.layout.slots_disjoint (slotOfIssued issued) slot (distinct _ issued unlisted))

theorem apartHeader (wf : HeapWF E H) (h : AmRange H w) {A : BitVec 64}
    (member : A ∈ H.areas) : NumDisjoint w (A,areaHeader) := by
  obtain ⟨prov,hr⟩ := wf.areaRegion _ member
  have header : Within (A,areaHeader) (⟨A,4096,prov,.metaArea⟩ : Region).range :=
    ⟨Nat.le_refl _,by dsimp [Region.range,areaHeader]; omega⟩
  cases h with
  | group hg kind sub =>
    apply NumDisjoint.within sub header (wf.layout.regions_disjoint hg hr ?_)
    rintro rfl
    cases kind
  | held issued _ sub =>
    obtain ⟨B,hB,k,hk,_,_,_,off,p,br⟩ := wf.layout.slot_within (slotOfIssued issued)
    by_cases eq : B = A
    · subst B
      exact .inr (by have lo := sub.1; dsimp only at lo ⊢; omega)
    · have different : (⟨B,4096,p,.metaArea⟩ : Region) ≠ ⟨A,4096,prov,.metaArea⟩ :=
        fun same => eq (congrArg Region.base same)
      apply NumDisjoint.within _ header (wf.layout.regions_disjoint br hr different)
      obtain ⟨left,right⟩ := sub
      change k < 101 at hk
      simp only [Within,Region.range,areaHeader,metaBytes] at off ⊢
      dsimp only [metaBytes] at left right
      omega

end AmRange

namespace AmBytes

variable {E : HeapEnv} {H : HeapState} {m z z' : KernelData} {W : List Range}

theorem trans (first : AmBytes H m z) (last : AmBytes H z z') : AmBytes H m z' :=
  fun w hw i hi => (last w hw i hi).trans (first w hw i hi)

theorem kept (wf : HeapWF E H) (inj : AllInjective z) (kb : KeptBytes z z' W)
    (low : ∀ u ∈ W, u.1.toNat + u.2 ≤ Memory.userLimit)
    (apart : ∀ w, AmRange H w → ∀ u ∈ W, NumDisjoint w u) : AmBytes H z z' := by
  intro w hw i hi
  obtain ⟨r,hr,part⟩ := hw.region wf
  have limit := Nat.le_trans part.2 (wf.regionsLow r hr)
  have addr := toNat_add_ofNat limit hi
  apply kb.bytes _ (by omega)
  intro u hu
  apply inj.apart (by change (w.1 + BitVec.ofNat 64 i).toNat + 1 ≤ _; rw [addr]; omega) (low _ hu)
  exact NumDisjoint.within (show Within (w.1 + BitVec.ofNat 64 i,1) w from
    ⟨by change w.1.toNat ≤ (w.1 + BitVec.ofNat 64 i).toNat; rw [addr]; omega,
     by change (w.1 + BitVec.ofNat 64 i).toNat + 1 ≤ _; rw [addr]; omega⟩) ⟨Nat.le_refl _,Nat.le_refl _⟩ (apart _ hw _ hu)

theorem live (wf : HeapWF E H) (h : AmBytes H m z) : BytesKept m z H.allocs := by
  intro w member
  obtain ⟨r,hr,⟨owner,kind⟩,left,right⟩ := wf.allocsGroup _ member
  exact h w (.group hr kind ⟨left,right⟩)

/-- An issued, unpublished metadata record keeps all 40 bytes. -/
theorem held (h : AmBytes H m z) {a} (issued : H.Issued a)
    (unlisted : a ∉ H.metaAddrs ++ H.freeAddrs) : BytesKept m z [(a,metaBytes)] := by
  intro w member
  obtain rfl := List.mem_singleton.mp member
  exact h _ (.held issued unlisted ⟨Nat.le_refl _,Nat.le_refl _⟩)

theorem links (h : AmBytes H m z) {a} (issued : H.Issued a)
    (unlisted : a ∉ H.metaAddrs ++ H.freeAddrs) : memLoad z a 128 = memLoad m a 128 := by
  exact memLoad_congr (h (a,16) (.held issued unlisted ⟨Nat.le_refl _,by dsimp [metaBytes]; omega⟩))

end AmBytes

end ProvableZdr.Mallocng
