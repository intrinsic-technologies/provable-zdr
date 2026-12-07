import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPost
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.AllocationKeys

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- The public allocation's new list head differs from every earlier live
object. Its exact return pointer can be used in the mode-to-chat handoff. -/
theorem samplerSeparation {l H s o rs} (slot : SamplerSlot l H s)
    (post : (mallocSpec (HeapReply (some l.tid))).post (heapCallAt l H s) o rs) :
    let base := reg s .rsp+8
    let p := word o.values 0
    p ≠ 0 → (∀ i<26, p ≠ Cleanup.transformerField s.external (base+80) i) ∧
      p ≠ memLoad s.external (base+368) 64 := by
  intro base p nz
  obtain ⟨tok,_⟩ := slot
  obtain ⟨_,J,hp,_,nul|issued⟩ := post
  · exact (nz nul.1).elim
  have fresh := (List.pairwise_cons.mp (issued.2.1 ▸ pointerKeys hp.inv)).1
  constructor
  · intro i hi
    rcases tok.built.owns i hi with zero|⟨n,own⟩
    · exact fun eqn => nz (eqn.trans zero)
    · exact fresh (_,n) own
  · obtain ⟨t,obj,vocab⟩ := tok.words
    rw [obj.vocab]
    exact fresh _ vocab.table

/-- All destructible transformer pointers lie in the retained main frame. -/
theorem transformerFieldsKept {m out base ranges} (keep : BytesKept m out ranges)
    (mem : (base,976) ∈ ranges) (i : Nat) (hi : i<26) :
    Cleanup.transformerField out (base+80) i = Cleanup.transformerField m (base+80) i := by
  let k := if i<2 then 32+8*i else if i<9 then 48+8*i else if i=9 then 128 else 136+8*(i-10)
  have fits : 80+k+64/8≤976 := by unfold k; split <;> (try split) <;> (try split) <;> omega
  have addr : base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) := by
    rw [BitVec.ofNat_add]; bv_omega
  change memLoad out (base+80+BitVec.ofNat 64 k) 64=memLoad m (base+80+BitVec.ofNat 64 k) 64
  rw [addr]
  exact FileHeap.fieldKept keep mem fits

/-- The native post retains the old objects' pointer fields in the destination
store. The claim is about the actual result register and the popped caller RSP. -/
theorem samplerReturnSeparation {l H s o rs} {z : KernelState} (slot : SamplerSlot l H s)
    (post : (mallocSpec (HeapReply (some l.tid))).post (heapCallAt l H s) o rs)
    (store : z.external=o.store) (stack : reg z .rsp=reg s .rsp+8) (rax : reg z .rax=word o.values 0) :
    reg z .rax ≠ 0 → (∀ i<26, reg z .rax ≠ Cleanup.transformerField z.external (reg z .rsp+80) i) ∧
      reg z .rax ≠ memLoad z.external (reg z .rsp+368) 64 := by
  rw [rax,store,stack]
  intro nonzero
  obtain ⟨transformer,tokenizer⟩ := samplerSeparation slot post nonzero
  obtain ⟨_,_,hp,_,_⟩ := post
  let base := reg s .rsp+8
  have keep : BytesKept s.external o.store (samplerKeep s.external base) := hp.keep
  have frame : (base,976) ∈ samplerKeep s.external base := by simp [samplerKeep]
  have vocab : memLoad o.store (base+368) 64 = memLoad s.external (base+368) 64 :=
    FileHeap.fieldKept keep frame (by decide : 368+64/8≤976)
  exact ⟨fun i hi => fun eqn => transformer i hi (eqn.trans (transformerFieldsKept keep frame i hi)),
    fun eqn => tokenizer (eqn.trans vocab)⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
