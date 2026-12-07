import ProvableZdr.Llama2c.MapWeights.EntryPlan

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete Llama2c.Calls

set_option maxRecDepth 12000 in
theorem entryStack {l ds H} (cut : CutState l .weights ds H) :
    let s := atPrefix l ds
    let sp := reg s .rsp
    sp.toNat%16=8 ∧ Readable s.external sp 8 ∧ Writable Img.image.code s.external (sp+232) 104 ∧
    Within (sp+232,104) (windowRange sp 1168 1144) ∧
    ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 sp 1168 1144 ∧ NumDisjoint (sp+232,104) (sp-1168,1168) := by
  let s := atPrefix l ds
  let sp := reg s .rsp
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  have win := slot.heap.window
  have high := slot.top
  have floor := slot.layout.stackBase
  change 0x419000 ≤ (sp+120+968).toNat-32712 at floor
  change (sp+120+968).toNat+56 ≤ 2^47-4096 at high
  have sum : (sp+120+968).toNat=sp.toNat+1088 := by bv_omega
  have low : 1168≤sp.toNat := by omega
  have bot : (sp-1168).toNat=sp.toNat-1168 := rsp_sub_toNat low
  have objectAddr : (sp+232).toNat=sp.toNat+232 := by bv_omega
  have objectIn : Within (sp+232,104) (windowRange sp 1168 1144) := by
    change (sp-1168).toNat ≤ (sp+232).toNat ∧ (sp+232).toNat+104 ≤ (sp-1168).toNat+(1168+1144); omega
  have oldBase := win.base
  change (sp+120+968-32712).toNat=(sp+120+968).toNat-32712 at oldBase
  have readable : Readable s.external sp 8 := by
    apply win.read.sub
    · change (sp+120+968-32712).toNat ≤ sp.toNat; omega
    · change sp.toNat+8 ≤ (sp+120+968-32712).toNat+(32712+56); omega
  have layout := slot.layout
  have foreign : Musl.Stdio.FileHeap.Foreign (heapEnv l) (sp-1168) (1168+1144) := by
    obtain ⟨reg,member,start,stop⟩ := layout.stackForeign
    change reg.1.toNat ≤ (sp+120+968-32712).toNat at start
    change (sp+120+968-32712).toNat+(32712+56) ≤ reg.1.toNat+reg.2 at stop
    exact ⟨reg,member,by omega,by omega⟩
  refine ⟨?_,readable,?_,objectIn,?_,?_⟩
  · have abi := slot.abi
    change sp.toNat%16=8
    change (sp+120+968).toNat%16=8 at abi
    omega
  · apply win.write.sub
    · change (sp+120+968-32712).toNat ≤ (sp+232).toNat; omega
    · change (sp+232).toNat+104 ≤ (sp+120+968-32712).toNat+32712; omega
  · exact ⟨layout.codeEq,layout.text,layout.rodata,layout.dataSeg,layout.tpEq,foreign,by change 0x419000 ≤ sp.toNat-1168; omega⟩
  · right; change (sp-1168).toNat+1168 ≤ (sp+232).toNat; omega

end ProvableZdr.Llama2c.MapWeights
