import ProvableZdr.Llama2c.MapWeights.BackSlot
import ProvableZdr.Llama2c.MapWeights.EntryPlan

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete

theorem MapperPops.extendsEntry {l ds finish ns} (h : MapperPops l ds finish ns) : ds <+: finish := by
  induction h with
  | start => exact List.prefix_refl _
  | travel _ turns _ ih => exact ih.trans (List.prefix_append _ turns)
  | malloc _ call _ ih =>
    obtain ⟨tail,_,rfl⟩ := call.interval
    exact ih.trans (List.prefix_append _ tail)

theorem Returned.savedAtBack {p : Plan} {l ds finish H ns o rs}
    (r : Ready p.withEndpointRanges) (post : Returned p.withEndpointRanges o rs)
    (cut : CutState l .weights ds H) (paid : MapperPops l ds finish ns)
    (mem : p.outer.mem=(atPrefix l ds).external) (store : o.store=(atPrefix l finish).external)
    (rsp : p.outer.rsp=reg (atPrefix l ds) .rsp) (pop : reg (atPrefix l finish) .rsp=p.outer.rsp+8) :
    Saved l .weightsBack finish := by
  let sp := p.outer.rsp
  have slot : WeightsSlot l ds H (atPrefix l ds) := cut.extra.2.2
  have top := slot.top
  rw [←rsp] at top
  change (sp+120+968).toNat+56 ≤ 2^47-4096 at top
  have low := slot.heap.window.low
  rw [←rsp] at low
  change 32712≤(sp+120+968).toNat at low
  have sum : (sp+120+968).toNat=sp.toNat+1088 := by bv_omega
  have keepWord (a : BitVec 64) (n i : Nat) {v} (member : (a,n) ∈ MapWeights.keep p.withEndpointRanges)
      (fits : i+8≤n) (bound : a.toNat+n≤AddressSpace.userAddressLimit) (small : v<2^64) :
      Word (atPrefix l ds) (a+BitVec.ofNat 64 i) 8 v → Word (atPrefix l finish) (a+BitVec.ofNat 64 i) 8 v :=
    post.keptStackWord r mem store member i fits bound small
  have first (i v) (fits : i+8≤104) (small : v<2^64) := keepWord sp 104 i (v:=v)
    (by simp [MapWeights.keep,Plan.withEndpointRanges,sp]) fits (by change sp.toNat+104≤2^47-4096; omega) small
  have caller (i v) (fits : i+8≤16) (small : v<2^64) := keepWord (sp+104) 16 i (v:=v)
    (p.endpointKeep (k:=(sp+104,16)) (by simp [endpointRanges,sp])) fits
    (by change (sp+104).toNat+16≤2^47-4096; bv_omega) small
  have main (i v) (fits : i+8≤56) (small : v<2^64) := keepWord (sp+120+920) 56 i (v:=v)
    p.mainSavesKeep fits (by change (sp+120+920).toNat+56≤2^47-4096; bv_omega) small
  obtain ⟨entered,tail,eq,pc,inner,base,ret,regs⟩ := cut.saved
  change reg (atPrefix l ds) .rsp+120=_ at base
  rw [←rsp] at base
  change sp+120=_ at base
  obtain ⟨builder,read,⟨reader,more,eq',readerPC,spills⟩,_⟩ := inner
  obtain ⟨suffix,extend⟩ := paid.extendsEntry
  refine ⟨entered,tail++suffix,by rw [←List.append_assoc,←eq,extend],pc,?_,?_,?_,?_⟩
  · refine ⟨⟨?_,?_⟩,?_,⟨reader,more++suffix,by rw [←List.append_assoc,←eq',extend],readerPC,?_⟩,fun impossible => by cases impossible⟩
    · rw [←base] at builder ⊢
      have addr : sp+120-8=sp+104+BitVec.ofNat 64 8 := by bv_omega
      rw [addr] at builder ⊢
      exact caller 8 0x4011f7 (by decide) (by decide) builder.1
    · rw [←base] at builder ⊢
      have addr : sp+120-16=sp+104+BitVec.ofNat 64 0 := by bv_omega
      rw [addr] at builder ⊢
      exact caller 0 (sp+120+80).toNat (by decide) (BitVec.isLt _) builder.2
    · rw [←base] at read ⊢
      have addr : sp+120-24=sp+BitVec.ofNat 64 96 := by bv_omega
      rw [addr] at read ⊢
      exact first 96 0x4021c8 (by decide) (by decide) read
    · intro save member
      have before := spills save member
      rw [←base] at before ⊢
      have range : save.2≤48 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have addr : sp+120-24-BitVec.ofNat 64 save.2 = sp+BitVec.ofNat 64 (96-save.2) := by bv_omega
      rw [addr] at before ⊢
      exact first _ _ (by omega) (BitVec.isLt _) before
  · change reg (atPrefix l finish) .rsp+112=_
    rw [pop,←base]; change sp+8+112=sp+120; bv_omega
  · rw [←base] at ret ⊢
    have addr : sp+120+968=sp+120+920+BitVec.ofNat 64 48 := by bv_omega
    rw [addr] at ret ⊢
    exact main _ _ (by decide) (by decide) ret
  · intro save member
    have before := regs save member
    rw [←base] at before ⊢
    have range : 920≤save.2 ∧ save.2≤960 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have addr : sp+120+BitVec.ofNat 64 save.2 = sp+120+920+BitVec.ofNat 64 (save.2-920) := by bv_omega
    rw [addr] at before ⊢
    exact main _ _ (by omega) (BitVec.isLt _) before

end ProvableZdr.Llama2c.MapWeights
