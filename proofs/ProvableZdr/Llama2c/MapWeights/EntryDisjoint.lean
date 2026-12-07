import ProvableZdr.Llama2c.MapWeights.EntryWindow

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete Musl.Stdio Llama2c.Calls

private theorem staticsBelow : ∀ k ∈ FileHeap.staticRanges, k.1.toNat+k.2 ≤ 0x419000 := by decide +kernel

set_option maxHeartbeats 2400000 in
theorem entryDisjoint {l ds H} (cut : CutState l .weights ds H) {p : Plan}
    (outer : p.outer.rsp=reg (atPrefix l ds) .rsp) (entry : p.outer.mem=(atPrefix l ds).external)
    (config : word p.outer.args 6=p.outer.rsp+200) (obj : word p.outer.args 7=p.outer.rsp+232)
    (mapWord : p.map=memLoad p.outer.mem (word p.outer.args 6+272) 64) :
    ∀ k∈keep p.withEndpointRanges, NumDisjoint k (word p.outer.args 7,104) ∧
      NumDisjoint k (p.outer.rsp-1168,1168) := by
  let sp := p.outer.rsp
  have slot : WeightsSlot l ds H (atPrefix l ds) := cut.extra.2.2
  have low := slot.layout.stackBase
  rw [←outer] at low
  change 0x419000 ≤ (sp+120+968).toNat-32712 at low
  have high := slot.top
  rw [←outer] at high
  change (sp+120+968).toNat + 56 ≤ 2^47-4096 at high
  have sum : (sp+120+968).toNat=sp.toNat+1088 := by bv_omega
  have addr (i : Nat) (hi : i≤1088) : (sp+BitVec.ofNat 64 i).toNat=sp.toNat+i :=
    toNat_add_ofNat (n := 1089) (by change sp.toNat+1089 ≤ 2^47; omega) (by omega)
  have objAddr : (word p.outer.args 7).toNat=sp.toNat+232 := obj ▸ addr 232 (by decide)
  have bot : (sp-1168).toNat=sp.toNat-1168 := rsp_sub_toNat (a:=sp) (k:=1168) (by omega)
  let safe (k : Range) := NumDisjoint k (word p.outer.args 7,104) ∧ NumDisjoint k (sp-1168,1168)
  have below (k : Range) (h : k.1.toNat+k.2≤0x419000) : safe k := by
    exact ⟨.inl (by dsimp only; rw [objAddr]; omega),.inl (by dsimp only; rw [bot]; omega)⟩
  have above (k : Range) (h : sp.toNat+336≤k.1.toNat) : safe k := by
    exact ⟨.inr (by dsimp only; rw [objAddr]; omega),.inr (by dsimp only; rw [bot]; omega)⟩
  have slotAt (k : Range) (lo : sp.toNat≤k.1.toNat)
      (hi : k.1.toNat+k.2≤sp.toNat+232 ∨ sp.toNat+336≤k.1.toNat) : safe k := by
    exact ⟨by simpa only [NumDisjoint,Prod.fst,Prod.snd,objAddr] using hi,
      .inr (by dsimp only; rw [bot]; omega)⟩
  have provenance := slot.provenance
  dsimp only at provenance
  rw [←entry,←outer,←config,←mapWord] at provenance
  obtain ⟨region,member,rlo,rhi⟩ := slot.layout.stackForeign
  rw [←outer] at rlo rhi
  have base := slot.heap.window.base
  rw [←outer] at base
  change (sp+120+968-32712).toNat=(sp+120+968).toNat-32712 at base
  change region.1.toNat≤(sp+120+968-32712).toNat at rlo
  change (sp+120+968-32712).toNat+(32712+56)≤region.1.toNat+region.2 at rhi
  have separated := provenance.2.2.1 region member
  have mapping (n : Nat) (fit : n≤7160352768) : safe (p.map,n) := by
    rcases separated with before|after_
    · change p.map.toNat+7160352768≤region.1.toNat at before
      exact ⟨.inl (by dsimp only; rw [objAddr]; omega),.inl (by dsimp only; rw [bot]; omega)⟩
    · exact above _ (by change _≤p.map.toNat; change region.1.toNat+region.2≤p.map.toNat at after_; omega)
  have mode := slot.argvHigh
  have path := slot.path.2.2.2.2.1
  rw [←entry,←outer] at mode path
  intro k hk
  change safe k
  rcases List.mem_append.mp hk with mand | extra
  · change k ∈ [_,_,_,_,_,_] at mand
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mand
    rcases mand with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mapping _ (by decide +kernel)
    · apply slotAt <;> dsimp only [Plan.withEndpointRanges] <;> rw [config] <;> change _ <;> bv_omega
    · apply slotAt <;> dsimp only [Plan.withEndpointRanges] <;> rw [config] <;> dsimp [sp] at * <;> bv_omega
    · apply slotAt <;> dsimp only [Plan.withEndpointRanges] <;> rw [config] <;> dsimp [sp] at * <;> bv_omega
    · exact below _ (by decide)
    · apply slotAt <;> dsimp only [Plan.withEndpointRanges]; exact Nat.le_refl _; exact .inl (by dsimp [sp]; omega)
  · rcases List.mem_append.mp extra with items|stat
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at items
      rcases items with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · apply slotAt <;> dsimp only <;> dsimp [sp] at * <;> bv_omega
      · exact below _ (by decide)
      · exact below _ (by decide)
      · exact mapping _ (Nat.le_refl _)
      all_goals first
        | exact below _ (by decide)
        | exact above _ (by dsimp only; dsimp [sp] at *; omega)
        | apply slotAt <;> dsimp only <;> dsimp [sp] at * <;> bv_omega
    · exact below _ (staticsBelow _ stat)

end ProvableZdr.Llama2c.MapWeights
