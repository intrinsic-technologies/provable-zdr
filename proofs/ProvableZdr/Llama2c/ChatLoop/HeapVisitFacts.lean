import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.BuildTokenizer.EncodeLookup

namespace ProvableZdr.Llama2c.ChatLoop
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio

/-- A non-null installed index maps each sorted record back to its vocabulary pointer. -/
def SortedValid (entry : KernelState) (m : KernelData) : Prop :=
  ∀ (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64),
    memLoad m (mainBase entry + 368) 64 = t.vocab →
    memLoad m (mainBase entry + 384) 64 = sorted → sorted ≠ 0 →
    ∃ src, Llama2c.BuildTokenizer.Encode.Sorted m sorted src ∧
      ∀ i < 32000, memLoad m (SortTree.cell sorted i) 64 = t.ptr m (src i)

/-- Model ownership and the installed vocabulary on the heap selected by this loop visit. -/
structure ChatVisitHeap (l : Launch) (entry : KernelState) (m : KernelData) (H : HeapState) : Prop where
  mainHeap : MainHeapState l entry m H
  sortedValid : SortedValid entry m

/-- The concrete activation binds its dependent loop facts to the actual chat entry. -/
noncomputable def chatHeapActivation (l : Launch) (entry : KernelState) (H : HeapState)
    (persistent : KernelData → Prop) (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) :
    Public.Activation :=
  { chatActivation l entry H persistent exit fault with heapFacts := ChatVisitHeap l entry }

/-- Only live sorted cells and vocabulary pointer words are needed. The destination's
    main-heap record already establishes the strings for the same frozen vocabulary. -/
theorem SortedValid.afterFrame {l entry m n H} (valid : SortedValid entry m)
    (srcHeap : MainHeapState l entry m H) (dstHeap : MainHeapState l entry n H)
    (vocabEq : memLoad n (mainBase entry + 368) 64 = memLoad m (mainBase entry + 368) 64)
    (slotEq : memLoad n (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64)
    (kept : ∀ r ∈ H.allocs, (r.2 = 512000 ∨ r.2 = 256000) →
      ∀ i < r.2, memByte n (r.1 + BitVec.ofNat 64 i) = memByte m (r.1 + BitVec.ofNat 64 i)) :
    SortedValid entry n := by
  intro t sorted vocab slot nz
  obtain ⟨src,S,ptr⟩ := valid t sorted (vocabEq.symm.trans vocab) (slotEq.symm.trans slot) nz
  obtain ⟨old,idx,hv,_,hs,_,rec,allocated,_⟩ := srcHeap.tokenizer
  obtain ⟨newT,_,hv',_,_,_,rec',_⟩ := dstHeap.tokenizer
  have voc : t.vocab = old.vocab := vocab.symm.trans (vocabEq.trans hv)
  have voc' : t.vocab = newT.vocab := vocab.symm.trans hv'
  have idxEq : idx = sorted := hs.symm.trans (slotEq.symm.trans slot)
  rw [idxEq] at allocated
  have live := allocated.resolve_left nz
  have mem : (t.vocab,256000) ∈ H.allocs := voc ▸ rec.vocab
  have cells : BytesKept m n [(sorted,512000), (t.vocab,256000)] := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact kept _ live (.inl rfl)
    · obtain rfl := List.mem_singleton.mp h
      exact kept _ mem (.inr rfl)
  have key (i : Nat) (hi : i < 32000) : memLoad n (SortTree.cell sorted i) 64 = t.ptr n (src i) := by
    have same := FileHeap.fieldKept cells (p := sorted) (n := 512000) List.mem_cons_self
      (off := 16*i) (bits := 64) (by omega)
    have bound := S.inside i hi
    have words := FileHeap.fieldKept cells (p := t.vocab) (n := 256000) (List.mem_cons_of_mem _ List.mem_cons_self)
      (off := 8*src i) (bits := 64) (by omega)
    exact same.trans ((ptr i hi).trans words.symm)
  have rd : Readable n sorted 512000 := (FileHeap.allocationAccess dstHeap.inv live).1
  refine ⟨src, ⟨rd, ?_, ?_, S.inside, S.covers, S.order⟩, key⟩
  · intro i hi
    have atCell : (SortTree.cell sorted i).toNat = sorted.toNat + 16*i :=
      toNat_add_ofNat rd.1 (by omega : 16*i < 512000)
    have cellRd : Readable n (SortTree.cell sorted i) 8 := rd.sub (by omega) (by omega)
    refine ⟨cellRd, ?_⟩
    rw [key i hi]
    have pEq : t.ptr n (src i) = newT.ptr n (src i) := by
      unfold Llama2c.BuildTokenizer.Tables.ptr Llama2c.BuildTokenizer.Tables.cell
      rw [voc']
    rw [pEq]
    exact (rec'.entries _ (S.inside i hi)).string
  · intro i hi
    have addr : SortTree.cell sorted i + 8 = sorted + BitVec.ofNat 64 (16*i + 8) := by
      unfold SortTree.cell; rw [BitVec.ofNat_add]; bv_omega
    rw [addr]
    have previous := S.id i hi
    rw [addr] at previous
    exact (FileHeap.fieldKept cells (p := sorted) (n := 512000) List.mem_cons_self
      (off := 16*i+8) (bits := 32) (by omega)).trans previous

end ProvableZdr.Llama2c.ChatLoop
