import ProvableZdr.Llama2c.Musl.Fn.QsortHeapOrder
import ProvableZdr.Llama2c.Musl.Fn.QsortPermutation

namespace ProvableZdr.Llama2c.Qsort
open SortTree

/-- The same tree descent in chronological order, so the proof can consume
one comparison and one corresponding record move at a time. -/
inductive Trail : Tree → Tree → List Nat → Prop where
  | stop (u : Tree) : Trail u u [u.root]
  | left {u last xs} : 2≤u.rank → Trail u.left last xs → Trail u last (u.root::xs)
  | right {u last xs} : 2≤u.rank → Trail u.right last xs → Trail u last (u.root::xs)

theorem Trail.appendStep {root u p} (h : Trail root u p) (branch : 2≤u.rank) :
    Trail root u.left (p++[u.left.root]) ∧ Trail root u.right (p++[u.right.root]) := by
  induction h with
  | stop u => exact ⟨.left branch (.stop _),.right branch (.stop _)⟩
  | left b t ih => exact ⟨.left b (ih branch).1,.left b (ih branch).2⟩
  | right b t ih => exact ⟨.right b (ih branch).1,.right b (ih branch).2⟩

theorem trailOfPath {root u p} (h : Path root u p) : Trail root u p.reverse := by
  induction h with
  | here => exact .stop _
  | left _ branch ih => simpa only [List.reverse_cons] using (ih.appendStep branch).1
  | right _ branch ih => simpa only [List.reverse_cons] using (ih.appendStep branch).2

theorem Trail.head {u last p} (t : Trail u last p) : ∃ xs, p=u.root::xs := by cases t <;> exact ⟨_,rfl⟩

theorem Trail.inside {u last p} (t : Trail u last p) : ∀ i ∈ p, InTree u i := by
  induction t with
  | stop u => intro i h; rw [List.mem_singleton] at h; exact h ▸ rootIn u
  | left branch _ ih =>
    intro i h; rcases List.mem_cons.mp h with rfl|mem
    · exact rootIn _
    · exact leftIn branch (ih i mem)
  | right branch _ ih =>
    intro i h; rcases List.mem_cons.mp h with rfl|mem
    · exact rootIn _
    · exact rightIn branch (ih i mem)

theorem Trail.finalIn {u last p} (t : Trail u last p) : InTree u last.root := by
  induction t with
  | stop u => exact rootIn _
  | left b _ ih => exact leftIn b ih
  | right b _ ih => exact rightIn b ih

/-- Consecutive path entries specify a record move. The last position receives
the key carried from the initial root. -/
def Along (a b : Keys) (carry : List UInt8) : List Nat → Prop
  | [] => True
  | i::rest => b i=(rest.head?.map a).getD carry ∧ Along a b carry rest

theorem alongOfIndex {a b : Keys} {carry : List UInt8} {xs : List Nat} (moves : ∀ k < xs.length,
    b (xs.getD k 0)=if k+1<xs.length then a (xs.getD (k+1) 0) else carry) : Along a b carry xs := by
  induction xs with
  | nil => trivial
  | cons i rest ih =>
    constructor
    · have head := moves 0 (by simp)
      cases rest with
      | nil => simpa using head
      | cons j tail => simpa using head
    · apply ih
      intro k hk
      have step := moves (k+1) (by simp; omega)
      simpa only [List.getD_cons_succ,List.length_cons,Nat.add_lt_add_iff_right] using step

theorem alongRotation {a : Keys} {p : List Nat} (unique : p.Nodup) :
    Along a (a ∘ sourceIndex p) (a (Sift.pathIndex p 0)) p.reverse := by
  apply alongOfIndex
  intro i hi
  rw [List.length_reverse] at hi ⊢
  change a (sourceIndex p (Sift.pathIndex p i))=if i+1<p.length then a (Sift.pathIndex p (i+1)) else _
  rw [sourceAt unique hi]
  by_cases more : i+1<p.length <;> simp only [nextOnPath,more,↓reduceIte]

end ProvableZdr.Llama2c.Qsort
