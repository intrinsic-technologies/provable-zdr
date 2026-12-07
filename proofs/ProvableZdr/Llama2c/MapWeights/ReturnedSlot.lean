import ProvableZdr.Llama2c.MapWeights.ReturnLocals
import ProvableZdr.Llama2c.MapWeights.FinalPrefix
import ProvableZdr.Llama2c.MapWeights.BackSlot

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

theorem FinalAt.readerSlot {l ds H q x o J stack tok emb qd kd vd ad gd dd ud cd}
    (cut : CutState l .weights ds H) (at_ : At l .weights (atPrefix l ds)) :
    let p := (physicalPlan l (atPrefix l ds) H).withEndpointRanges
    let grants := [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]
    FinalAt p grants (FinalC p tok emb qd kd vd ad gd dd ud cd) o J →
    (Ladder.trace P l.initial q).ending = .exhausted → atPrefix l q=x.machine →
    Agrees instrs.lifting x → Running x l.tid (Llama2c.ReadCheckpoint.block 22 (Fn.read_checkpoint.b22 place_read_checkpoint)
      o.values o.store stack) → MapperPops l ds q (grants.map (fun a => a.alloc.bytes)) →
    WeightsBackSlot l q J (atPrefix l q) := by
  intro p grants fa ex state ag run paid
  let s := atPrefix l ds
  let plan := physicalPlan l s H
  let sp := reg s .rsp
  have r := readyAtWeights cut at_
  have post := returned r fa
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  obtain ⟨rsp,rsi,rdi,mapWord⟩ := planPointers cut
  change plan.outer.rsp=sp at rsp
  change word p.outer.args 6=plan.outer.rsp+200 at rsi
  change word p.outer.args 7=plan.outer.rsp+232 at rdi
  rw [rsp] at rsi rdi
  obtain ⟨_,pop,store⟩ := fa.readerReturn ex state ag run
  have locals := post.readerLocals cut at_ fa ag run
  rw [←state] at locals
  have cell : (sp+120+16,8) ∈ keep p := by
    rw [←rsp]; apply plan.endpointKeep; simp [endpointRanges]
  have path : (memLoad s.external (sp+120+16) 64,8) ∈ keep p := by
    rw [←rsp]; apply plan.endpointKeep; simp [endpointRanges,plan,physicalPlan]
  have files := fa.live.checkpointFiles (l:=l) (s:=s) (z:=atPrefix l q) rfl store slot.toCheckpointFiles cell path
  have dest : word p.outer.args 7 = sp+120+80+32 := by rw [rdi]; bv_omega
  have mapped : (p.map,7160352768) ∈ keep p := by
    apply plan.endpointKeep
    simp [endpointRanges,p,Plan.withEndpointRanges,plan,s]
  have owned := fa.weightPrefix r slot rfl store rfl rsi dest mapWord.symm mapped
  have compute := fa.weightsCompute r slot rfl store rsi dest mapWord.symm
  have control : MxcsrDefault (atPrefix l q) := state ▸ fa.readerMxcsr r ag run
  have sizes : grants.map (fun a => a.alloc.bytes) = Allocation.all.map Allocation.bytes := by
    rw [←fa.grants,List.map_map]; rfl
  exact post.weightsBackSlot r slot rfl store rsp pop locals files owned control compute (sizes ▸ paid)

end ProvableZdr.Llama2c.MapWeights
