import ProvableZdr.Llama2c.BuildTokenizer.FreeMemory
import ProvableZdr.Llama2c.BuildTokenizer.RecordApart

namespace ProvableZdr.Llama2c.BuildTokenizer.Free
open X86 X86Proofs LinuxUser LinuxUserProofs Mallocng

/-- A range survives the first i frees precisely when it belonged to the
    initial heap and its base differs from each released address. -/
theorem Plan.survives (p : Plan) (i : Nat) (a : Range) : a∈p.remaining i ↔ a∈p.initial.allocs ∧ ∀ j<i, a.1≠p.address j := by
  induction i with
  | zero => simp [Plan.remaining]
  | succ i ih =>
    rw [Plan.remaining,List.mem_filter,ih,bne_iff_ne]
    constructor
    · rintro ⟨⟨owned,prior⟩,last⟩; refine ⟨owned,?_⟩
      intro j hj; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
      · exact prior j lt
      · exact last
    · rintro ⟨owned,all_⟩; exact ⟨⟨owned,fun j hj => all_ j (by omega)⟩,all_ i (by omega)⟩

structure Allocations (p : Plan) : Prop where
  heap : HeapInv p.env p.outer.mem p.initial
  records : Records p.tables p.initial p.outer.mem 32000
  sorted : p.sorted=0 ∨ (p.sorted,512000)∈p.initial.allocs

private theorem distinct {p : Plan} (a : Allocations p) {x y n k} (hx : (x,n)∈p.initial.allocs) (hy : (y,k)∈p.initial.allocs)
    (nx : 0<n) (ny : 0<k) (size : n≠k) : x≠y := by
  intro eq; subst y
  have sep := Build.apartMembers (Calloc.allocs_disjoint a.heap) hx hy (by intro h; exact size (congrArg Prod.snd h))
  change x.toNat+n≤x.toNat ∨ x.toNat+k≤x.toNat at sep
  omega

private theorem otherPiece {p : Plan} (a : Allocations p) {x n} (hx : (x,n)∈p.initial.allocs) (large : 28<n) {i} (hi : i<32000) : x≠p.piece i := by
  have limit : (Calls.Tokenizer.piece i).length≤27 := (Calls.Tokenizer.pieceSize i hi).2.1
  exact distinct a hx (a.records.entries i hi).owned (by omega) (by omega) (by omega)

theorem Allocations.vocab {p i} (a : Allocations p) (le : i≤32000) : (p.tables.vocab,256000)∈p.remaining i := by
  apply (p.survives i _).mpr; refine ⟨a.records.vocab,?_⟩
  intro j hj; rw [Plan.address,ite_eq_left (by omega)]
  exact otherPiece a a.records.vocab (by decide) (by omega)

theorem Allocations.owned {p i} (a : Allocations p) (le : i≤32002) :
    p.address i=0 ∨ ∃ n, (p.address i,n)∈p.remaining i := by
  by_cases piece : i<32000
  · rw [Plan.address,ite_eq_left piece]; refine .inr ⟨_,(p.survives i _).mpr ⟨(a.records.entries i piece).owned,?_⟩⟩
    intro j hj; rw [Plan.address,ite_eq_left (by omega)]
    exact a.records.distinct i piece j (by omega) (by omega)
  · by_cases table : i=32000
    · subst i; exact .inr ⟨256000,a.vocab (Nat.le_refl _)⟩
    · by_cases score : i=32001
      · subst i; refine .inr ⟨128000,(p.survives 32001 _).mpr ⟨a.records.scores,?_⟩⟩
        intro j hj; by_cases prev : j<32000
        · rw [show p.address j=p.piece j by simp [Plan.address,prev]]; exact otherPiece a a.records.scores (by decide) prev
        · obtain rfl : j=32000 := by omega
          exact distinct a a.records.scores a.records.vocab (by decide) (by decide) (by decide)
      · obtain rfl : i=32002 := by omega
        rcases a.sorted with null|live
        · exact .inl null
        · refine .inr ⟨512000,(p.survives 32002 _).mpr ⟨live,?_⟩⟩
          intro j hj; by_cases prev : j<32000
          · rw [show p.address j=p.piece j by simp [Plan.address,prev]]; exact otherPiece a live (by decide) prev
          · rcases (by omega : j=32000 ∨ j=32001) with rfl|rfl
            · exact distinct a live a.records.vocab (by decide) (by decide) (by decide)
            · exact distinct a live a.records.scores (by decide) (by decide) (by decide)

end ProvableZdr.Llama2c.BuildTokenizer.Free
