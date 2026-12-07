import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerMapping
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerFresh
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenObjects

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- The native post from malloc carries the checkpoint mapping and the retained
token records into the same return heap. Its new regions remain disjoint from
the entire mapping, including on a failed allocation. -/
theorem samplerObjectsAfter {l H s z o J} (slot : SamplerSlot l H s)
    (hp : HeapPost (samplerMappedCall l H s) o J) (stored : o.store=z.external)
    (allocs : ∀ a∈H.allocs, a∈J.allocs) (bytes : BytesKept s.external z.external H.allocs)
    (loc : MainLocals l J z (reg s .rsp+8)) (bp : reg z .rbp=reg s .rsp+8+368)
    (control : MxcsrDefault z) :
    Tokenized l J z (reg s .rsp+8) := by
  let base := reg s .rsp+8
  have old := slot.1
  have tr := old.built
  obtain ⟨post,offHeap,read⟩ := samplerMappedPost hp
  have keep : BytesKept s.external z.external (samplerKeep s.external base) := stored ▸ post.keep
  have main : (base,976)∈samplerKeep s.external base := by simp [samplerKeep]
  have fields := transformerFieldsKept keep main
  have wordAt (k bits : Nat) (bound : k+bits/8≤976) :
      memLoad z.external (base+BitVec.ofNat 64 k) bits=memLoad s.external (base+BitVec.ofNat 64 k) bits :=
    FileHeap.fieldKept keep main bound
  have address (n : Nat) : base+80+BitVec.ofNat 64 n=base+BitVec.ofNat 64 (80+n) := by
    rw [BitVec.ofNat_add]; bv_omega
  have fieldAt (n bits : Nat) (bound : 80+n+bits/8≤976) :
      memLoad z.external (base+80+BitVec.ofNat 64 n) bits=memLoad s.external (base+80+BitVec.ofNat 64 n) bits := by
    rw [address]
    exact wordAt _ _ bound
  have transformer : Cleanup.Transformer l J z base := by
    refine ⟨loc.transformer,?_,?_,?_,(fieldAt 264 32 (by decide)).trans tr.fd,
      stored ▸ FileHeap.descriptors post.frame 3 (.inl ⟨_,rfl⟩) tr.descriptor,
      (fieldAt 280 64 (by decide)).trans tr.length,?_⟩
    · intro i hi
      dsimp only
      rw [fields i hi]
      rcases tr.owns i hi with null|⟨n,live⟩
      · exact .inl null
      · exact .inr ⟨n,allocs _ live⟩
    · intro i hi j hj
      rw [fields i hi,fields j (by omega)]
      exact tr.distinct i hi j hj
    · rw [fields 9 (by decide)]; exact tr.classifier
    · unfold Cleanup.modelBase
      have ptr : memLoad z.external (base+80+272) 64=memLoad s.external (base+80+272) 64 := fieldAt 272 64 (by decide)
      rw [ptr]
      obtain ⟨aligned,bound,foreign,_,_⟩ := tr.mapping
      exact ⟨aligned,bound,foreign,offHeap,stored ▸ read⟩
  have tokRead : Readable z.external (base+368) 544 := by
    have offset : base+368=(base+968)-600 := by bv_normalize
    rw [offset]
    exact loc.heap.window.readAt (by decide : 600≤32712) (by decide)
  obtain ⟨t,obj,vocab⟩ := old.words
  have tok := tokenObjectsAfterFrame obj vocab bp (stored ▸ post.inv) allocs bytes tokRead
    (fun k bits _ fit => wordAt k bits fit)
  have zeroAfter : (Memory.space z.external).mappingAt? 0 = none := by
    rw [← stored]
    exact (post.mappingAt_pageZero old.heap.inv.1 (by decide)).trans old.zero
  have stackLow : 0x419000 ≤ (scratchBase (heapCallAt l H s)).toNat := by
    have addr : scratchBase (heapCallAt l H s) = (base + 968) - 2000 := by
      unfold scratchBase; rw [heapCallAt_rsp]; dsimp [base, stackScratch]; bv_omega
    have pos := old.heap.window.at_ (by decide : 2000 ≤ 32712)
    have bot : 0x419000 ≤ (base + 968).toNat - 32712 := old.layout.stackBase
    rw [addr]
    change ((base + 968) - 2000).toNat = (base + 968).toNat - 2000 at pos
    omega
  have gsAfter : GsGlobal z.external :=
    stored ▸ old.compute.gs.afterHeap old.heap.inv post old.layout.dataSeg rfl stackLow
  have read80 : Readable z.external (base + 80) 264 := by
    have offset : base + 80 = (base + 968) - 888 := by bv_omega
    rw [offset]
    exact loc.heap.window.readAt (by decide : 888 ≤ 32712) (by decide : 264 ≤ 888 + 56)
  have compute := old.compute.afterTokenizerFrame gsAfter allocs bytes read80
    (fun k bits _ fit => wordAt k bits fit)
  exact ⟨loc,bp,transformer,⟨t,tok⟩,zeroAfter,control,compute⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
