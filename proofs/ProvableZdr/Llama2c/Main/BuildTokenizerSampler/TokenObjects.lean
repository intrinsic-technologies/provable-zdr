import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Objects
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Vocabulary
import ProvableZdr.Llama2c.BuildTokenizer.Data
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Launch.TransformerCompute

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- None of the four sampler fields lies in a live user allocation. -/
theorem allocsAfterStores {l H s base} {z : KernelState} {W} (old : MainLocalsMem l H s base)
    (fr : KeptBytes s.external z.external W) (writes : ∀ r∈W, MainStore base r) :
    BytesKept s.external z.external H.allocs := by
  intro a ha i hi
  have w := old.heap.window
  have low := (FileHeap.allocationAccess old.heap.inv ha).1.1
  have addr := toNat_add_ofNat low hi
  apply fr.bytes _ (by rw [addr]; omega)
  intro r hr
  obtain ⟨k,hk,fit,eq⟩ := (writes r hr).window
  have dis := Llama2c.Calls.alloc_foreign old.heap.inv ha (w.foreignAt old.layout.stackForeign hk fit)
  have pos := w.at_ hk
  have floor := w.low
  have top := w.high
  apply w.injective.apart (by rw [addr]; omega) (by rw [eq,pos]; omega)
  unfold NumDisjoint at dis ⊢
  dsimp only at *
  rw [eq,addr]
  omega

/-- The destructor and decoder receive the same tables after the native call.
The allocator may replace the heap and move its metadata. Main's retained frame
and live allocated bytes preserve every object field and token record. -/
theorem tokenObjectsAfterFrame {E H J s z base t}
    (obj : Cleanup.Tokenizer H s base t 0)
    (vocab : ChatLoop.Activation.Vocabulary s.external H (base+368) t)
    (bp : reg z .rbp=base+368) (inv : HeapInv E z.external J)
    (survive : ∀ r∈H.allocs, r∈J.allocs) (bytes : BytesKept s.external z.external H.allocs)
    (read : Readable z.external (base+368) 544)
    (saved : ∀ k n : Nat, 80≤k → k+n/8≤976 →
      memLoad z.external (base+BitVec.ofNat 64 k) n=memLoad s.external (base+BitVec.ofNat 64 k) n) :
    Cleanup.Tokenizer J z base t 0 ∧ ChatLoop.Activation.Vocabulary z.external J (base+368) t := by
  have records := obj.records.acrossHeap inv survive bytes
  have fieldEq (i : Nat) (hi : i<26) :
      Cleanup.transformerField z.external (base+80) i = Cleanup.transformerField s.external (base+80) i := by
    let k := if i<2 then 32+8*i else if i<9 then 48+8*i else if i=9 then 128 else 136+8*(i-10)
    have fits : 80+k+64/8≤976 := by unfold k; split <;> (try split) <;> (try split) <;> omega
    have addr : base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) := by rw [BitVec.ofNat_add]; bv_omega
    change memLoad z.external (base+80+BitVec.ofNat 64 k) 64=memLoad s.external (base+80+BitVec.ofNat 64 k) 64
    rw [addr]
    exact saved _ _ (by omega) fits
  have atVocab : memLoad z.external (base+368) 64=t.vocab := (saved 368 64 (by decide) (by decide)).trans obj.vocab
  have atMax : memLoad z.external (base+368+28) 32=27 := by
    have addr : base+368+28=base+BitVec.ofNat 64 396 := by bv_omega
    rw [addr]
    exact (saved 396 32 (by decide) (by decide)).trans (addr ▸ vocab.maximum)
  refine ⟨⟨bp,atVocab,(saved 376 64 (by decide) (by decide)).trans obj.scores,
    (saved 384 64 (by decide) (by decide)).trans obj.index,(saved 392 32 (by decide) (by decide)).trans obj.count,
    records,.inl rfl,?_⟩,⟨read,atVocab,atMax,?_,records.vocab,fun i hi => (records.entries i hi).owned,
    fun i hi => (records.entries i hi).string⟩⟩
  · intro i hi
    dsimp only
    rw [fieldEq i hi]
    intro nz
    obtain ⟨v,sc,zero,all⟩ := obj.separate i hi nz
    exact ⟨v,sc,zero,fun j hj => (obj.records.pointerKept bytes hj) ▸ all j hj⟩
  · intro x
    have limit := x.toNat_lt
    let k := 400+2*x.toNat
    have addr : ChatLoop.Decode.byteAddress (base+368) x = base+BitVec.ofNat 64 k := by
      unfold ChatLoop.Decode.byteAddress k
      rw [BitVec.ofNat_add]; bv_omega
    have last : ChatLoop.Decode.byteAddress (base+368) x+1 = base+BitVec.ofNat 64 (k+1) := by
      rw [addr,BitVec.ofNat_add]; bv_omega
    obtain ⟨a,b⟩ := vocab.pair x
    rw [addr] at a
    rw [last] at b
    rw [last,addr]
    exact ⟨(saved k 8 (by dsimp [k]; omega) (by dsimp [k]; omega)).trans a,
      (saved (k+1) 8 (by dsimp [k]; omega) (by dsimp [k]; omega)).trans b⟩

/-- Main's local stores (`base - 8` and `[base + 48, base + 80)`) preserve `GS = 64`,
    the 264-byte transformer prefix, and all live heap bytes for `TransformerCompute`. -/
theorem transformerComputeAfterStores {l H s base} {z : KernelState} {W}
    (old : MainLocalsMem l H s base) (comp : TransformerCompute H s.external base)
    (fr : KeptBytes s.external z.external W) (writes : ∀ r∈W, MainStore base r) :
    TransformerCompute H z.external base := by
  have w := old.heap.window
  have pos := w.at_ (by decide : 968≤32712)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  simp only [BitVec.add_sub_cancel] at pos
  have low := w.low
  have high := w.high
  have bot := old.layout.stackBase
  have gsKept : GsGlobal z.external := by
    apply comp.gs.afterKeptBytes w.injective fr
    intro r hr
    have b := (writes r hr).bounds old
    refine ⟨by omega, Or.inl ?_⟩
    change (0x417324 : BitVec 64).toNat + 4 ≤ r.1.toNat
    have : (0x417324 : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
    omega
  have read80 : Readable z.external (base+80) 264 := by
    have a : base+80 = (base+968)-888 := by bv_omega
    rw [a]
    exact fr.readable (w.readAt (by decide : 888≤32712) (by decide : 264≤888+56))
  exact comp.afterTokenizerFrame gsKept (fun _ h => h) (allocsAfterStores old fr writes) read80
    (objectWordAfterStores old fr writes)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
