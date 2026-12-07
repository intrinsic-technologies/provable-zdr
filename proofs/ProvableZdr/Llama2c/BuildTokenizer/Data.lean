import ProvableZdr.Llama2c.BuildTokenizer.Records
import ProvableZdr.Llama2c.BuildTokenizer.BuildIndex
import ProvableZdr.Llama2c.Musl.Fn.Bsearch
import ProvableZdr.Llama2c.Musl.Stdio.HeapAllocation
import ProvableZdr.Llama2c.Basic.Contracts

namespace ProvableZdr.Llama2c.BuildTokenizer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Calls.Tokenizer

theorem Records.put {t H m i} (h : Records t H m i) (more : i<32000) (added : EntryAt t H m i)
    (fresh : ∀ j<i, t.ptr m j≠t.ptr m i) :
    Records t H m (i+1) := by
  refine ⟨by omega,h.vocab,h.scores,?_,?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | rfl
    · exact h.entries j before
    · exact added
  · intro a ha b hb ne
    by_cases ai : a=i
    · subst a; exact (fresh b (by omega)).symm
    by_cases bi : b=i
    · subst b; exact fresh a (by omega)
    exact h.distinct a (by omega) b (by omega) ne

private theorem keptRead {m m' A p n} (kept : BytesKept m m' A) (live : (p,n)∈A)
    (off bits : Nat) (bound : off+bits/8≤n) :
    memLoad m' (p+BitVec.ofNat 64 off) bits=memLoad m (p+BitVec.ofNat 64 off) bits := by
  apply memLoad_congr
  intro i hi
  rw [BitVec.add_assoc,←BitVec.ofNat_add]
  exact kept (p,n) live (off+i) (by omega)

theorem Records.pointerKept {t H m m' n} (h : Records t H m n) (kept : BytesKept m m' H.allocs) {i : Nat}
    (hi : i<n) : t.ptr m' i=t.ptr m i :=
  keptRead kept h.vocab (8*i) 64 (by have := h.bound; omega)

theorem Records.acrossHeap {t H H' m m' n E} (h : Records t H m n) (inv : HeapInv E m' H')
    (survive : ∀ x∈H.allocs,x∈H'.allocs) (kept : BytesKept m m' H.allocs) : Records t H' m' n := by
  have bound := h.bound
  have stable (i : Nat) (hi : i<n) : t.ptr m' i=t.ptr m i := h.pointerKept kept hi
  refine ⟨h.bound,survive _ h.vocab,survive _ h.scores,?_,fun i hi j hj ne => by
    rw [stable i hi,stable j hj]; exact h.distinct i hi j hj ne⟩
  intro i hi
  have e := h.entries i hi
  have ptr := stable i hi
  have score := keptRead kept h.scores (4*i) 32 (by omega)
  have newLive := survive _ e.owned
  have access := (FileHeap.allocationAccess inv newLive).1
  refine ⟨ptr ▸ newLive,?_,score.trans e.score⟩
  rw [ptr]
  refine ⟨e.string.1,access,?_⟩
  intro j hj
  have boundJ : j<(piece i).length+1 := by simpa using hj
  have byte := keptRead kept e.owned j 8 (by omega)
  exact byte.trans (e.string.2.2 j hj)

/-- The actual public malloc post preserves all earlier vocabulary and score
    entries on both the allocation and the NULL paths. -/
theorem Records.afterMalloc {t m n} {hc : HeapCall} {o rs}
    (h : Records t hc.H m n) (same : hc.call.mem=m) (post : (mallocSpec replyRule).post hc o rs) :
    ∃ H', HeapPost hc o H' ∧ Records t H' o.store n ∧
      ((word o.values 0=0 ∧ H'.allocs=hc.H.allocs) ∨ NewAlloc hc.E o.store hc.H H' (word o.values 0) (word hc.call.args 7).toNat) := by
  obtain ⟨_,H',heap,kept,alloc⟩ := post
  refine ⟨H',heap,h.acrossHeap heap.inv ?_ (same ▸ kept),alloc⟩
  intro x hx
  rcases alloc with null | live
  · exact null.2 ▸ hx
  · rw [live.2.1]; exact List.mem_cons_of_mem _ hx

/-- A comparison can directly use the initialized vocabulary pointer cell. -/
theorem Records.operand {t H m n E} (h : Records t H m n) (heap : HeapInv E m H) {i : Nat} (hi : i<n) :
    Bsearch.Operand m (t.cell i) (piece i) := by
  have read := (FileHeap.allocationAccess heap h.vocab).1
  have bound := h.bound
  have at_ : (t.cell i).toNat=t.vocab.toNat+8*i := toNat_add_ofNat read.1 (by omega : 8*i<256000)
  exact ⟨read.sub (by omega) (by omega),(h.entries i hi).string⟩

end ProvableZdr.Llama2c.BuildTokenizer
