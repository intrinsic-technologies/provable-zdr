import ProvableZdr.Llama2c.MapWeights.Room
import ProvableZdr.Llama2c.MapWeights.EntryHeap
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete Llama2c.Calls

noncomputable def physicalPlan (l : Launch) (s : KernelState) (H : HeapState) : Plan :=
  { outer := ⟨argsOf (Machine.ThreadContext.capture s),s.external⟩
    map := memLoad s.external (reg s .rsp+200+272) 64
    env := heapEnv l
    initial := H
    tp := 0x418078
    keep := []
    tid := l.tid
    above := 1144 }

theorem planPointers {l ds H} (cut : CutState l .weights ds H) :
    let s := atPrefix l ds
    let p := physicalPlan l s H
    p.outer.rsp = reg s .rsp ∧ word p.outer.args 6=p.outer.rsp+200 ∧
    word p.outer.args 7=p.outer.rsp+232 ∧ p.map=memLoad p.outer.mem (word p.outer.args 6+272) 64 := by
  let s := atPrefix l ds
  let p := physicalPlan l s H
  let sp := reg s .rsp
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  have rsp : p.outer.rsp=sp := by simp only [p,physicalPlan,Call.rsp,word,argsOf_get]; rfl
  obtain ⟨dst,config,map⟩ := argumentsAtCut cut
  change reg s .rdi=sp+200+32 at dst
  change reg s .rsi=sp+200 at config
  have rsi : word p.outer.args 6=sp+200 := by
    have id : word p.outer.args 6=reg s .rsi := by simp only [p,physicalPlan,word,argsOf_get]; rfl
    exact id.trans config
  have rdi : word p.outer.args 7=sp+232 := by
    have id : word p.outer.args 7=reg s .rdi := by simp only [p,physicalPlan,word,argsOf_get]; rfl
    rw [id,dst]; bv_omega
  have r6 : word p.outer.args 6=p.outer.rsp+200 := rsp ▸ rsi
  have r7 : word p.outer.args 7=p.outer.rsp+232 := rsp ▸ rdi
  have mapWord : p.map=memLoad p.outer.mem (word p.outer.args 6+272) 64 := by rw [rsi]; rfl
  exact ⟨rsp,r6,r7,mapWord⟩

theorem mapperSavedReturn {l ds H} (cut : CutState l .weights ds H)
    (at_ : At l .weights (atPrefix l ds)) :
    memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64 = 0x4020d8 := by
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
  have oldBase := win.base
  change (sp+120+968-32712).toNat=(sp+120+968).toNat-32712 at oldBase
  have readable : Readable s.external sp 8 := by
    apply win.read.sub
    · change (sp+120+968-32712).toNat ≤ sp.toNat; omega
    · change sp.toNat+8 ≤ (sp+120+968-32712).toNat+(32712+56); omega
  apply Llama2c.Main.BuildTokenizerSampler.loadOfWord (s:=s) (a:=sp) (n:=8) (value:=0x4020d8) readable (by decide) _ at_.2.1 (by decide)
  change sp.toNat+8≤2^47-4096
  omega

end ProvableZdr.Llama2c.MapWeights
