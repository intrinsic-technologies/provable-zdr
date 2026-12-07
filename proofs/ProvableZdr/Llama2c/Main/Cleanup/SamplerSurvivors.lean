import ProvableZdr.Llama2c.Main.Cleanup.SamplerRecords

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Musl.Stdio Mallocng

set_option maxHeartbeats 1100000

private theorem samplerField {s l H o J i} (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (hi : i<26) : let obj := (reg s .rsp+8)+80
    transformerField o.store obj i=transformerField s.external obj i := by
  let base := reg s .rsp+8
  have word_ (off : Nat) (fit : 80+off+8≤976) :
      memLoad o.store (base+80+BitVec.ofNat 64 off) 64=memLoad s.external (base+80+BitVec.ofNat 64 off) 64 := by
    rw [show base+80+BitVec.ofNat 64 off=base+BitVec.ofNat 64 (80+off) by rw [BitVec.ofNat_add]; bv_omega]
    exact samplerKeptWord post (off:=80+off) fit
  apply word_
  split <;> (try split) <;> (try split) <;> omega

/-- The actual free post filters out the sampler address. Every transformer field,
    tokenizer allocation and sorted index survives that filter. -/
theorem samplerSurvivors {l H s z o J} (slot : FreeSamplerSlot l H s)
    (old : HeapInv (heapEnv l) s.external H)
    (post : HeapPost (freeCallAt l H s) o J freeScratch none)
    (allocs : J.allocs=H.allocs.filter (·.1 != reg s .rdi)) (bytes : BytesKept s.external o.store J.allocs)
    (arg : reg s .rdi=memLoad s.external (reg s .rsp+8+56) 64)
    (store : z.external=o.store) (sp : reg z .rsp=reg s .rsp+8)
    (bx : reg z .rbx=reg s .rbx) (bp : reg z .rbp=reg s .rbp)
    (res : Resources l z (reg z .rsp)) : SamplerFreedSlot l J z := by
  let base := reg s .rsp+8
  let hc := freeCallAt l H s
  obtain ⟨⟨_,tr,t,sorted,tok⟩,sample,apart⟩ := slot
  have pointer : word hc.call.args 7=reg s .rdi := freeCallAt_rdi l H s
  have p : reg s .rdi=0 ∨ (reg s .rdi,256000)∈H.allocs := arg.symm ▸ sample
  have kept {a n} (h : (a,n)∈H.allocs) (ne : a≠reg s .rdi) : (a,n)∈J.allocs := by
    rw [allocs,List.mem_filter]; exact ⟨h,bne_iff_ne.mpr ne⟩
  have different : t.vocab≠reg s .rdi := by
    by_cases null : reg s .rdi=0
    · obtain ⟨r,member,_,low,_⟩ := old.1.allocsGroup _ tok.records.vocab
      have floor := old.1.regionsAboveZero r member
      intro eq; rw [eq,null] at low
      change r.base.toNat≤0 at low; change 4096≤r.base.toNat at floor; omega
    · have other := (apart (arg ▸ null)).2
      rw [tok.vocab,←arg] at other; exact other.symm
  have recs := recordsAfterSampler (hc:=hc) tok.records old (pointer.symm ▸ p)
    (pointer.symm ▸ different) post (pointer.symm ▸ allocs) bytes
  have field (i : Nat) (hi : i<26) :
      transformerField z.external (base+80) i=transformerField s.external (base+80) i := by
    rw [store]; exact samplerField post hi
  have words (off bits : Nat) (fit : off+bits/8≤976) :
      memLoad z.external (base+BitVec.ofNat 64 off) bits=memLoad s.external (base+BitVec.ofNat 64 off) bits := by
    rw [store]; exact samplerKeptWord post fit
  have objectWord (off bits : Nat) (fit : 80+off+bits/8≤976) :
      memLoad z.external (base+80+BitVec.ofNat 64 off) bits=memLoad s.external (base+80+BitVec.ofNat 64 off) bits := by
    rw [show base+80+BitVec.ofNat 64 off=base+BitVec.ofNat 64 (80+off) by rw [BitVec.ofNat_add]; bv_omega]
    exact words _ _ fit
  change WithTokenizer l J z (reg z .rsp)
  refine ⟨res,?_⟩
  rw [sp]
  constructor
  · refine ⟨bx.trans tr.object,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [field i hi]
      rcases tr.owns i hi with zero|⟨n,owned⟩
      · exact .inl zero
      · by_cases null : transformerField s.external (base+80) i=0
        · exact .inl null
        · refine .inr ⟨n,kept owned ?_⟩
          intro eq
          have live : reg s .rdi ≠ 0 := eq ▸ null
          exact ((apart (arg ▸ live)).1 i hi) (arg.symm.trans eq.symm)
    · intro i hi j hj; rw [field i hi,field j (by omega)]; exact tr.distinct i hi j hj
    · rw [field 9 (by decide)]; exact tr.classifier
    · exact (objectWord 264 32 (by decide)).trans tr.fd
    · obtain ⟨table,fd,description,selected,member,get,kind⟩ := tr.descriptor
      rw [store]
      exact ⟨table,fd,description,post.frame.currentFileTable.trans selected,member,
        post.frame.openFile_static get (.inl ⟨_,kind⟩),kind⟩
    · exact (objectWord 280 64 (by decide)).trans tr.length
    · rw [store]; exact samplerMapped post tr.mapping
  · refine ⟨t,sorted,bp.trans tok.object,(words 368 64 (by decide)).trans tok.vocab,
      (words 376 64 (by decide)).trans tok.scores,(words 384 64 (by decide)).trans tok.index,
      (words 392 32 (by decide)).trans tok.count,store ▸ recs,?_,?_⟩
    · exact tok.indexOwned.imp_right (fun owned => kept owned (samplerDifferent old p owned (by decide) (by decide)))
    · intro i hi; dsimp only; rw [field i hi]; intro live
      obtain ⟨v,sc,idx,entries⟩ := tok.separate i hi live
      refine ⟨v,sc,idx,?_⟩
      intro j hj
      have cell : t.ptr o.store j=t.ptr s.external j :=
        FileHeap.fieldKept (off:=8*j) (bits:=64) bytes recs.vocab (by omega)
      rw [store,cell]; exact entries j hj

end ProvableZdr.Llama2c.Main.Cleanup
