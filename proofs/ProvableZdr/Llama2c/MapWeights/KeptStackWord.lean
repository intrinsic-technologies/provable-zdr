import ProvableZdr.Llama2c.MapWeights.CallerKeep
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs Mallocng Composition Concrete Llama2c.Main.BuildTokenizerSampler

theorem Returned.keptStackWord {p o rs s t v} {base : BitVec 64} {n : Nat} (r : Ready p) (post : Returned p o rs)
    (start : p.outer.mem=s.external) (finish : o.store=t.external)
    (member : (base,n) ∈ MapWeights.keep p) (offset : Nat) (fits : offset+8≤n) (top : base.toNat+n≤AddressSpace.userAddressLimit)
    (wordFits : v<2^64) (saved : Composition.Word s (base+BitVec.ofNat 64 offset) 8 v) :
    Composition.Word t (base+BitVec.ofNat 64 offset) 8 v := by
  have upper : base.toNat+n ≤ Memory.userLimit := Nat.le_trans top (by decide)
  have addr := toNat_add_ofNat (a := base) upper (show offset<n by omega)
  have addrTop : (base+BitVec.ofNat 64 offset).toNat+8≤AddressSpace.userAddressLimit := by rw [addr]; omega
  have before := (r.heap.keepMapped _ member).sub (b := base+BitVec.ofNat 64 offset) (k := 8)
    (by dsimp only; rw [addr]; omega) (by dsimp only; rw [addr]; omega)
  have after_ := (post.readable _ member).sub (b := base+BitVec.ofNat 64 offset) (k := 8)
    (by dsimp only; rw [addr]; omega) (by dsimp only; rw [addr]; omega)
  have value := loadOfWord (start ▸ before) (by decide) addrTop saved wordFits
  have same : memLoad o.store (base+BitVec.ofNat 64 offset) 64 =
      memLoad p.outer.mem (base+BitVec.ofNat 64 offset) 64 := by
    apply memLoad_congr
    intro i hi
    have h := post.frame _ member (offset+i) (by change offset+i<n; change i<8 at hi; omega)
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h
  rw [start,finish] at same
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt wordFits] using
    (Llama2c.Main.BuildTokenizerSampler.wordOfLoad (finish ▸ after_) (by decide) addrTop (same.trans value))

end ProvableZdr.Llama2c.MapWeights
