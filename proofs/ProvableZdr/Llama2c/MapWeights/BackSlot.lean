import ProvableZdr.Llama2c.MapWeights.KeptStackWord
import ProvableZdr.Llama2c.MapWeights.PageBound
import ProvableZdr.Llama2c.MapWeights.Contract
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete Llama2c.Main.BuildTokenizerSampler

/-- The returned mapper keeps the caller's first 104 stack bytes. Recover
    a physical spill word at its original address after RSP has advanced. -/
private theorem savedWord {p o rs s t v} (r : Ready p) (post : Returned p o rs)
    (start : p.outer.mem=s.external) (finish : o.store=t.external)
    (offset : Nat) (fits : offset+8≤104) (top : p.outer.rsp.toNat+104≤AddressSpace.userAddressLimit)
    (wordFits : v<2^64) (saved : Composition.Word s (p.outer.rsp+BitVec.ofNat 64 offset) 8 v) :
    Composition.Word t (p.outer.rsp+BitVec.ofNat 64 offset) 8 v := by
  exact post.keptStackWord r start finish (by simp [keep]) offset fits top wordFits saved

/-- Combine the native preserved frame with the actual ten paid returns.
    The latter bounds every compatible receipt history at the back cut. -/
theorem Returned.weightsBackSlot {p o rs l ds finish H J} (post : Returned p o rs)
    (r : Ready p) (slot : WeightsSlot l ds H (atPrefix l ds))
    (mem : p.outer.mem = (atPrefix l ds).external) (store : o.store = (atPrefix l finish).external)
    (sp : p.outer.rsp = reg (atPrefix l ds) .rsp)
    (pop : reg (atPrefix l finish) .rsp = p.outer.rsp+8)
    (locals : MainLocalsMem l J (atPrefix l finish) (reg (atPrefix l ds) .rsp+120))
    (files : CheckpointFiles l J (atPrefix l finish) (reg (atPrefix l ds) .rsp+120))
    (weights : WeightPrefix l J (atPrefix l finish) (reg (atPrefix l ds) .rsp+120))
    (control : MxcsrDefault (atPrefix l finish))
    (compute : WeightsCompute J (atPrefix l finish).external (reg (atPrefix l ds) .rsp+120))
    (paid : MapperPops l ds finish (Allocation.all.map Allocation.bytes)) :
    WeightsBackSlot l finish J (atPrefix l finish) := by
  have base : reg (atPrefix l ds) .rsp+120 = reg (atPrefix l finish) .rsp+112 := by rw [pop,sp]; bv_omega
  have top := slot.top
  have low := slot.heap.window.low
  rw [←sp] at top low
  change ((p.outer.rsp+120)+968).toNat+56 ≤ 2^47-4096 at top
  change 32712 ≤ ((p.outer.rsp+120)+968).toNat at low
  have limit : p.outer.rsp.toNat+104≤AddressSpace.userAddressLimit := by
    change _ ≤ 2^47-4096
    bv_omega
  refine ⟨base ▸ locals,base ▸ files,?_,?_,?_,base ▸ weights,mapperBackAllowance slot paid,control,base ▸ compute⟩
  · have h := savedWord r post mem store 64 (by decide) limit (by decide : 512 < 2^64) (sp ▸ slot.steps)
    rw [pop,show p.outer.rsp+8+56=p.outer.rsp+64 by bv_omega]
    exact h
  · have h := savedWord r post mem store 72 (by decide) limit (by decide : 1 < 2^64) (sp ▸ slot.seed)
    rw [pop,show p.outer.rsp+8+64=p.outer.rsp+72 by bv_omega]
    exact h
  · have h := savedWord r post mem store 80 (by decide) limit (by decide : 0x3f66666600000000 < 2^64) (sp ▸ slot.options)
    rw [pop,show p.outer.rsp+8+72=p.outer.rsp+80 by bv_omega]
    exact h

end ProvableZdr.Llama2c.MapWeights
