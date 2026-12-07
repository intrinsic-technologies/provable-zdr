import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerCut

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- The inlined sampler fields lie in the retained portion of main's frame. -/
theorem SamplerFields.ofHeapKeep {m out base} (fields : SamplerFields m base)
    (keep : BytesKept m out (samplerKeep m base)) : SamplerFields out base := by
  have frame : (base,976) ∈ samplerKeep m base := by simp [samplerKeep]
  exact ⟨(FileHeap.fieldKept keep frame (by decide : 48+32/8≤976)).trans fields.vocab,
    (FileHeap.fieldKept keep frame (by decide : 64+64/8≤976)).trans fields.options,
    (FileHeap.fieldKept keep frame (by decide : 72+64/8≤976)).trans fields.seed⟩

/-- Project the same native malloc result to the sampler account, main's memory,
and the return register on both the NULL and successful allocation branches. -/
theorem samplerPost {l H s o rs} (site : At l .sampler s) (slot : SamplerSlot l H s)
    (post : (mallocSpec (HeapReply (some l.tid))).post (heapCallAt l H s) o rs) :
    let base := reg s .rsp+8
    ∃ J, HeapPost (heapCallAt l H s) o J ∧ Budget.CallCharge (some 256000) (word o.values 0) H J ∧
      (word o.values 0 = 0 ∨ (word o.values 0,256000) ∈ J.allocs) ∧ SamplerFields o.store base ∧
      BeforeChat o.store ∧ memLoad o.store (base-1729) 8=0 ∧ memLoad o.store (base-1217) 8=0 := by
  intro base
  obtain ⟨tok,fields⟩ := slot
  obtain ⟨_,J,heap,_,result⟩ := post
  have bytes : (word (heapCallAt l H s).call.args 7).toNat=256000 := by
    rw [heapCallAt_rdi, show reg s .rdi=256000 from site.2.1.2]
    decide
  have keep : BytesKept s.external o.store (samplerKeep s.external base) := heap.keep
  refine ⟨J,heap,?_,?_,fields.ofHeapKeep keep,tok.beforeChat.ofSamplerKeep keep,
    sentinelsOfHeapKeep tok.toMainLocalsMem keep⟩
  · rw [←bytes]
    exact heap.charge
  · rcases result with null|issued
    · exact .inl null.1
    · apply Or.inr
      rw [issued.2.1,bytes]
      exact List.mem_cons_self

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
