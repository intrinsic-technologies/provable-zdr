import ProvableZdr.Llama2c.Musl.Fn.QsortBuild

namespace ProvableZdr.Llama2c.Qsort
open SortTree

def InTree (u : Tree) (i : Nat) : Prop := u.start≤i ∧ i<u.endIdx

theorem rootIn (u : Tree) : InTree u u.root := u.root_inside

theorem leftIn {u : Tree} {i : Nat} (branch : 2≤u.rank) (h : InTree u.left i) : InTree u i := by
  have ⟨a,b,c,_,_⟩ := u.partition branch
  have := u.right.root_inside; have := u.root_inside
  unfold InTree at *; omega

theorem rightIn {u : Tree} {i : Nat} (branch : 2≤u.rank) (h : InTree u.right i) : InTree u i := by
  have ⟨a,b,c,_,_⟩ := u.partition branch
  have := u.left.root_inside; have := u.root_inside
  unfold InTree at *; omega

theorem partitionIn {u : Tree} {i : Nat} (branch : 2≤u.rank) (h : InTree u i) :
    i=u.root ∨ InTree u.left i ∨ InTree u.right i := by
  have ⟨a,b,c,_,_⟩ := u.partition branch
  have root : u.root=u.endIdx-1 := rfl
  unfold InTree at *; omega

theorem leftRightDisjoint {u : Tree} {i : Nat} (branch : 2≤u.rank) (h : InTree u.left i) : ¬ InTree u.right i := by
  have adj := (u.partition branch).2.1
  unfold InTree at *; omega

theorem leftBelow {u : Tree} {i : Nat} (branch : 2≤u.rank) (h : InTree u.left i) : i<u.root := by
  have ⟨_,adj,stop,_,_⟩ := u.partition branch; have := u.right.root_inside
  unfold InTree at *; omega

theorem rightBelow {u : Tree} {i : Nat} (branch : 2≤u.rank) (h : InTree u.right i) : i<u.root := by
  have stop := (u.partition branch).2.2.1
  unfold InTree at *; omega

abbrev Keys := Nat → List UInt8

/-- A max-heap on the indicated Leonardo tree, using the same lexicographic
byte ordering that compare_tokens implements. -/
inductive Heap (a : Keys) : Tree → Prop where
  | leaf {u} : u.rank≤1 → Heap a u
  | branch {u} : 2≤u.rank → Heap a u.left → Heap a u.right →
      a u.left.root≤a u.root → a u.right.root≤a u.root → Heap a u

def Children (a : Keys) (u : Tree) := 2≤u.rank → Heap a u.left ∧ Heap a u.right

theorem Heap.children {a u} (h : Heap a u) : Children a u := by
  intro split
  cases h with
  | leaf h => omega
  | branch _ l r _ _ => exact ⟨l,r⟩

theorem Heap.top {a u} (h : Heap a u) {i} (inside : InTree u i) : a i≤a u.root := by
  induction h with
  | @leaf u small =>
    have size := leafGeometry small; have root : u.root=u.endIdx-1 := rfl
    unfold InTree at inside; rw [show i=u.root by omega]; exact List.le_refl _
  | branch branch _ _ l r ihL ihR =>
    rcases partitionIn branch inside with eq|left|right
    · rw [eq]; exact List.le_refl _
    · exact List.le_trans (ihL left) l
    · exact List.le_trans (ihR right) r

theorem Heap.congr {a b u} (h : Heap a u) (agree : ∀ i, InTree u i → b i=a i) : Heap b u := by
  induction h with
  | leaf small => exact .leaf small
  | @branch u bch _ _ l r ihL ihR =>
    refine .branch bch (ihL (fun i h => agree i (leftIn bch h))) (ihR (fun i h => agree i (rightIn bch h))) ?_ ?_
    · rw [agree _ (leftIn bch (rootIn _)),agree _ (rootIn _)]; exact l
    · rw [agree _ (rightIn bch (rootIn _)),agree _ (rootIn _)]; exact r

theorem Children.make {a u} (h : Children a u) (leaves : 2≤u.rank → a u.left.root≤a u.root ∧ a u.right.root≤a u.root) :
    Heap a u := by
  by_cases branch : 2≤u.rank
  · exact .branch branch (h branch).1 (h branch).2 (leaves branch).1 (leaves branch).2
  · exact .leaf (by omega)

end ProvableZdr.Llama2c.Qsort
