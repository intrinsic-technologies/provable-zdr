import ProvableZdr.Llama2c.Main.Cleanup.UserBound
import ProvableZdr.Llama2c.Main.Cleanup.PushState
import ProvableZdr.Llama2c.Calls.HeapApart
import ProvableZdr.Llama2c.Main.Cleanup.RetainedRecords

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Calls Musl.Stdio

theorem Transformer.initialized {l H s base} (obj : Transformer l H s base) (h : HeapInv (heapEnv l) s.external H) :
    H.ctx.initDone ≠ 0 := by
  intro cold
  obtain ⟨n,owned⟩ := (obj.owns 9 (by decide)).resolve_left obj.classifier
  simp only [HeapState.allocs,(h.1.empty cold).2.2.2.1,List.filterMap_nil,List.not_mem_nil] at owned

/-- All destructors push at base - 8. The original main frame and every live
allocation lie outside those eight bytes in the selected address space. -/
structure DestructorMemory (l : Launch) (H : HeapState) (s z : KernelState) (base : BitVec 64) : Prop where
  frame : ∀ k bits : Nat, k+bits/8≤976 →
    memLoad z.external (base+BitVec.ofNat 64 k) bits = memLoad s.external (base+BitVec.ofNat 64 k) bits
  allocations : BytesKept s.external z.external H.allocs
  read : ∀ {p n}, Readable s.external p n → Readable z.external p n
  file : DescriptorIs s.external 3 (.file l.ports.model) → DescriptorIs z.external 3 (.file l.ports.model)

private theorem timerDescriptor {l : Launch} {s m} (hist : ReturnStores s m) (seen : DescriptorIs s 3 (.file l.ports.model)) :
    DescriptorIs m 3 (.file l.ports.model) := by
  induction hist with
  | start => exact seen
  | expire _ found target _ tm ih =>
    obtain ⟨table,entry,description,selected,descriptor,get,kind⟩ := ih
    exact ⟨table,entry,description,selected,descriptor,expiredKernel_static _ entry.openFileId description get
      (.inl ⟨_,kind⟩) _ _ _ _ tm found target,kind⟩

private theorem timerByte {m n p} (hist : ReturnStores m n) : memByte n p=memByte m p := by
  induction hist with
  | start => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem DestructorMemory.ofPush {l H s z base m pc} (stack : Resources l s base)
    (inv : HeapInv (heapEnv l) s.external H) (hist : ReturnStores s.external m)
    (push : CallPush {s with external:=m} z (base-8) pc) : DestructorMemory l H s z base := by
  let w := (stack.retime hist).window
  have fr := push.frame
  have pos := w.at_ (k:=968) (by decide)
  change ((base+968)-968).toNat=(base+968).toNat-968 at pos
  rw [BitVec.add_sub_cancel] at pos
  have below : (base-8).toNat=(base+968).toNat-976 := by
    have q := w.at_ (k:=976) (by decide)
    change ((base+968)-976).toNat=(base+968).toNat-976 at q
    rwa [show base+968-976=base-8 by bv_omega] at q
  have low := w.low
  have high := w.high
  refine ⟨?_,?_,fun h => fr.readable (hist.readable h),?_⟩
  · intro k bits fit
    have address := toNat_add_ofNat (a:=base) (n:=977) (by omega) (show k<977 by omega)
    refine (fr.load_disj w.injective (by rw [address]; omega) ?_).trans (hist.load _ _)
    intro r member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨?_,.inr ?_⟩
    · change (base-8).toNat+8 ≤ Memory.userLimit; omega
    · change (base-8).toNat+8 ≤ (base+BitVec.ofNat 64 k).toNat; omega
  · intro a owned i hi
    have bounded := (FileHeap.allocationAccess inv owned).1.1
    have addr := toNat_add_ofNat bounded hi
    refine (fr.bytes _ (by rw [addr]; omega) ?_).trans (timerByte hist)
    intro r member
    obtain rfl := List.mem_singleton.mp member
    have foreign : FileHeap.Foreign (heapEnv l) (base-8) 8 := by
      rw [←show base+968-976=base-8 by bv_omega]
      exact stack.window.foreignAt stack.foreignStack (k:=976) (by decide) (by decide)
    have dis := alloc_foreign inv owned foreign
    apply w.injective.apart (by rw [addr]; omega) (by change (base-8).toNat+8 ≤ Memory.userLimit; omega)
    unfold NumDisjoint at dis ⊢
    dsimp only at dis ⊢
    rw [addr]; omega
  · intro seen
    obtain ⟨b,store⟩ := fr.eq
    rw [store]
    exact timerDescriptor (l:=l) (s:=s.external) (m:=m) hist seen

theorem DestructorMemory.field {l H s z base} (mem : DestructorMemory l H s z base) (i : Nat) (hi : i<26) :
    transformerField z.external (base+80) i=transformerField s.external (base+80) i := by
  have word_ (k : Nat) (fits : 80+k+8≤976) :
      memLoad z.external (base+80+BitVec.ofNat 64 k) 64=memLoad s.external (base+80+BitVec.ofNat 64 k) 64 := by
    rw [show base+80+BitVec.ofNat 64 k=base+BitVec.ofNat 64 (80+k) by rw [BitVec.ofNat_add]; bv_omega]
    exact mem.frame _ _ fits
  apply word_
  split <;> (try split) <;> (try split) <;> omega

theorem DestructorMemory.transformer {l H s z base} (mem : DestructorMemory l H s z base)
    (t : Transformer l H s base) (bx : reg z .rbx=base+80) : Transformer l H z base := by
  have load (offset bits : Nat) (hi : 80+offset+bits/8≤976) :
      memLoad z.external (base+80+BitVec.ofNat 64 offset) bits=memLoad s.external (base+80+BitVec.ofNat 64 offset) bits := by
    rw [show base+80+BitVec.ofNat 64 offset=base+BitVec.ofNat 64 (80+offset) by rw [BitVec.ofNat_add]; bv_omega]
    exact mem.frame _ _ hi
  have ptr : modelBase z.external base=modelBase s.external base := load 272 64 (by decide)
  refine ⟨bx,fun i hi => mem.field i hi ▸ t.owns i hi,?_,?_,?_,mem.file t.descriptor,?_,?_⟩
  · intro i hi j hj
    rw [mem.field i hi,mem.field j (by omega)]
    exact t.distinct i hi j hj
  · rw [mem.field 9 (by decide)]
    exact t.classifier
  · exact (load 264 32 (by decide)).trans t.fd
  · exact (load 280 64 (by decide)).trans t.length
  · rw [ptr]
    obtain ⟨aligned,cap,foreign,regions,rd⟩ := t.mapping
    exact ⟨aligned,cap,foreign,regions,mem.read rd⟩

theorem DestructorMemory.tokenizer {l H s z base t sorted} (mem : DestructorMemory l H s z base)
    (obj : Tokenizer H s base t sorted) (inv : HeapInv (heapEnv l) z.external H)
    (bp : reg z .rbp=base+368) : Tokenizer H z base t sorted := by
  refine ⟨bp,(mem.frame 368 64 (by decide)).trans obj.vocab,(mem.frame 376 64 (by decide)).trans obj.scores,
    (mem.frame 384 64 (by decide)).trans obj.index,(mem.frame 392 32 (by decide)).trans obj.count,
    recordsAfterPush obj.records inv mem.allocations,obj.indexOwned,?_⟩
  intro i hi
  dsimp only
  rw [mem.field i hi]
  intro nonzero
  obtain ⟨v,sc,index,entries⟩ := obj.separate i hi nonzero
  refine ⟨v,sc,index,?_⟩
  intro j hj
  have cell : t.ptr z.external j=t.ptr s.external j :=
    FileHeap.fieldKept (off:=8*j) (bits:=64) mem.allocations obj.records.vocab (by omega)
  rw [cell]; exact entries j hj

theorem DestructorMemory.beforeSampler {l H s z base} (data_ : DestructorMemory l H s z base)
    (was : BeforeSampler l H s base) (frame : Resources l z base) (transformer : Transformer l H z base)
    (inv : HeapInv (heapEnv l) z.external H) (bp : reg z .rbp=reg s .rbp) : BeforeSampler l H z base := by
  obtain ⟨⟨_,_,t,sorted,old⟩,sample,separate⟩ := was
  have sampler : memLoad z.external (base+56) 64=memLoad s.external (base+56) 64 := data_.frame 56 64 (by decide)
  have vocab : memLoad z.external (base+368) 64=memLoad s.external (base+368) 64 := data_.frame 368 64 (by decide)
  have tokens := data_.tokenizer old inv (bp.trans old.object)
  refine ⟨⟨frame,transformer,t,sorted,tokens⟩,?_,?_⟩
  · rw [sampler]; exact sample
  · rw [sampler,vocab]; intro live
    obtain ⟨others,index⟩ := separate live
    refine ⟨?_,index⟩
    intro i hi
    rw [data_.field i hi]; exact others i hi

theorem Resources.destructorReturnBound {l s base} (stack : Resources l s base) :
    (base-8).toNat+8≤AddressSpace.userAddressLimit := by
  have size := stack.userTop
  have pos := stack.window.at_ (k:=976) (by decide)
  change (base+968-976).toNat=(base+968).toNat-976 at pos
  rw [show base+968-976=base-8 by bv_omega] at pos
  have floor := stack.window.low
  omega

end ProvableZdr.Llama2c.Main.Cleanup
