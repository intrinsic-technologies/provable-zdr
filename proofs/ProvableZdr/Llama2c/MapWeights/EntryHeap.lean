import ProvableZdr.Llama2c.MapWeights.EntryRanges

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete Musl.Stdio Llama2c.Main.BuildTokenizerSampler Llama2c.Calls

set_option maxHeartbeats 2400000 in
theorem entryHeap {l ds H} (cut : CutState l .weights ds H) {p : Plan}
    (outer : p.outer.rsp=reg (atPrefix l ds) .rsp) (entry : p.outer.mem=(atPrefix l ds).external)
    (config : word p.outer.args 6=p.outer.rsp+200)
    (mapWord : p.map=memLoad p.outer.mem (word p.outer.args 6+272) 64) :
    HeapHere (heapEnv l) H 0x418078 (keep p.withEndpointRanges) p.outer.mem p.outer.rsp 1168 1144 := by
  let s := atPrefix l ds
  let sp := p.outer.rsp
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  have old := entryHeapWindow cut
  dsimp only at old
  rw [←outer,←entry] at old
  have hi := old.window.high
  change p.outer.rsp.toNat + 1144 ≤ 2^47 at hi
  have low := slot.layout.stackBase
  rw [←outer] at low
  change 0x419000 ≤ (sp+120+968).toNat-32712 at low
  have sum : (sp+120+968).toNat = sp.toNat+1088 := by have := old.window.low; bv_omega
  have bot : (sp-1168).toNat=sp.toNat-1168 := rsp_sub_toNat old.window.low
  have stack (a : BitVec 64) (n : Nat) (pos : 1≤n) (lo : sp.toNat≤a.toNat) (top : a.toNat+n≤sp.toNat+1144) :
      RangeAt H p.outer.mem (a,n) := by
    have sub : Within (a,n) (windowRange sp 1168 1144) := by
      change (sp-1168).toNat ≤ a.toNat ∧ a.toNat+n≤(sp-1168).toNat+(1168+1144)
      rw [bot]; have := old.window.low; change 1168 ≤ sp.toNat at this; omega
    have slim : keepRange (a,n)=(a,n) := by simp [keepRange,Nat.max_eq_right pos]
    refine ⟨?_,?_,?_,?_⟩
    · change Readable p.outer.mem a (max 1 n); rw [Nat.max_eq_right pos]; exact old.window.read.sub sub.1 sub.2
    · rw [slim]; intro reg hr
      exact NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ (old.stackOff.regions reg hr).symm
    · exact NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ old.stackOff.ctx.symm
    · right; change 0x4180ac+4≤a.toNat; omega
  have prov := slot.provenance
  dsimp only at prov
  rw [←entry,←outer,←config,←mapWord] at prov
  have mapOK (n : Nat) (pos : 1≤n) (fits : n≤7160352768) : RangeAt H p.outer.mem (p.map,n) := by
    have sub : Within (p.map,n) (p.map,7160352768) := ⟨Nat.le_refl _,Nat.add_le_add_left fits _⟩
    have gap (r) (within : Within r ((0x416fa0,0x1220) : Range)) :=
      NumDisjoint.within sub within (prov.2.2.1 _ slot.layout.dataSeg)
    have tls := prov.2.2.1 ((0x418060,0x150) : Range) (by simp [heapEnv])
    refine ⟨?_,?_,gap _ (by constructor <;> decide),
      NumDisjoint.within sub (by constructor <;> decide : Within (errnoAddr 0x418078,4) (0x418060,0x150)) tls⟩
    · change Readable _ _ (max 1 n); rw [Nat.max_eq_right pos]; exact prov.2.2.2.2.sub sub.1 sub.2
    · intro r hr; change NumDisjoint (p.map,max 1 n) r.range; rw [Nat.max_eq_right pos]
      exact NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ (prov.2.2.2.1 r hr)
  have retained {k} (h : k∈samplerKeep p.outer.mem (sp+120)) : RangeAt H p.outer.mem k :=
    ⟨old.keepMapped _ h,old.keepOff _ h⟩
  have gs : RangeAt H p.outer.mem (0x417324,4) := by
    refine ⟨entry ▸ slot.gs.1,?_,by left; decide,by left; decide⟩
    intro r hr
    exact NumDisjoint.within (by constructor <;> decide : Within (keepRange (0x417324,4)) (0x416fa0,0x1220))
      ⟨Nat.le_refl _,Nat.le_refl _⟩ (cut.heap.inv.1.regionsForeign _ hr _ slot.layout.dataSeg).symm
  have image := imageRangesAt cut
  have arg := argumentRangesAt cut
  dsimp only at arg
  rw [←entry] at image arg
  rw [←outer] at arg
  have every (k) (h : k∈keep p.withEndpointRanges) : RangeAt H p.outer.mem k := by
    rcases List.mem_append.mp h with mandatory|extra
    · change k ∈ [_,_,_,_,_,_] at mandatory
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mandatory
      rcases mandatory with rfl|rfl|rfl|rfl|rfl|rfl
      · exact mapOK _ (by decide +kernel) (by decide +kernel)
      · dsimp only [Plan.withEndpointRanges]; rw [config]; apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
      · dsimp only [Plan.withEndpointRanges]; rw [config]; apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
      · dsimp only [Plan.withEndpointRanges]; rw [config]; apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
      · exact gs
      · apply stack _ _ (by decide) (Nat.le_refl _); dsimp [sp]; omega
    · rcases List.mem_append.mp extra with items|stat
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at items
        rcases items with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
        · exact image.1
        · exact image.2
        · exact mapOK _ (by decide) (Nat.le_refl _)
        · apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
        · apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
        · apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
        · apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
        · apply retained; simp [samplerKeep]
        · apply retained; simp [samplerKeep]
        · exact arg.1
        · exact arg.2
        · apply stack _ _ (by decide) <;> dsimp only [sp] <;> bv_omega
      · apply retained; exact List.mem_append_right _ stat
  exact { old with keepMapped := fun k h => (every k h).1, keepOff := fun k h => (every k h).2 }

end ProvableZdr.Llama2c.MapWeights
