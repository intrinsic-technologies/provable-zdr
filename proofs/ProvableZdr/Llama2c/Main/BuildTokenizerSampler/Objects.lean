import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.StackStores
import ProvableZdr.Llama2c.Main.Cleanup.Slots

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- Every word above the sampler on main's frame survives both the inlined
sampler initialization and the mode comparison calls. -/
theorem objectWordAfterStores {l H s base} {z : KernelState} {W}
    (old : MainLocalsMem l H s base) (fr : KeptBytes s.external z.external W)
    (writes : ∀ r∈W, MainStore base r) (k n : Nat) (lo : 80≤k) (hi : k+n/8≤976) :
    memLoad z.external (base+BitVec.ofNat 64 k) n=memLoad s.external (base+BitVec.ofNat 64 k) n := by
  have w := old.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have top := w.high
  have floor := w.low
  have addr := toNat_add_ofNat (a:=base) (n:=977) (by omega) (show k<977 by omega)
  apply fr.load_disj w.injective (by rw [addr]; omega)
  intro r hr
  have b := (writes r hr).bounds old
  exact ⟨by omega,.inr (by change r.1.toNat+r.2≤(base+BitVec.ofNat 64 k).toNat; rw [addr]; omega)⟩

theorem transformerAfterStores {l H s base} {z : KernelState} {W}
    (old : MainLocalsMem l H s base) (t : Cleanup.Transformer l H s base)
    (fr : KeptBytes s.external z.external W) (writes : ∀ r∈W, MainStore base r)
    (obj : reg z .rbx = base+80) : Cleanup.Transformer l H z base := by
  have load (k n : Nat) (hi : 80+k+n/8≤976) :
      memLoad z.external (base+80+BitVec.ofNat 64 k) n=memLoad s.external (base+80+BitVec.ofNat 64 k) n := by
    have addr : base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) := by rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    exact objectWordAfterStores old fr writes (80+k) n (by omega) hi
  have fieldEq (i : Nat) (hi : i<26) :
      Cleanup.transformerField z.external (base+80) i=Cleanup.transformerField s.external (base+80) i := by
    apply load
    split <;> (try split) <;> (try split) <;> omega
  have ptr : memLoad z.external (base+80+272) 64=memLoad s.external (base+80+272) 64 :=
    load 272 64 (by decide)
  refine ⟨obj,fun i hi => fieldEq i hi ▸ t.owns i hi,?_,?_,(load 264 32 (by decide)).trans t.fd,
    ?_,(load 280 64 (by decide)).trans t.length,?_⟩
  · intro i hi j hj
    rw [fieldEq i hi,fieldEq j (by omega)]
    exact t.distinct i hi j hj
  · rw [fieldEq 9 (by decide)]; exact t.classifier
  · obtain ⟨_,store⟩ := fr.eq
    rw [store]; exact t.descriptor
  · unfold Cleanup.modelBase
    rw [ptr]
    obtain ⟨aligned,cap,foreign,regions,rd⟩ := t.mapping
    exact ⟨aligned,cap,foreign,regions,fr.readable rd⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
