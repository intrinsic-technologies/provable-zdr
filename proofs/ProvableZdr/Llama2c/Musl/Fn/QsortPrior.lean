import ProvableZdr.Llama2c.Musl.Fn.QsortTerminal

namespace ProvableZdr.Llama2c.Qsort
open SortTree

/-- The remaining records fit within the smaller adjacent Leonardo size.
Musl tests this inequality before appending a singleton on a separate mask. -/
def Stable (u : Tree) := 32000-u.endIdx≤size (u.rank-1)

/-- A previously completed tree is a heap. When its root has passed
the final-size comparison it also dominates all older roots. -/
inductive Prior (a : Keys) : List Tree → Prop where
  | nil : Prior a []
  | cons {u rest} : Heap a u → Prior a rest → (Stable u → ∀ v∈rest, a v.root≤a u.root) → Prior a (u::rest)

theorem Prior.parts {a u rest} (h : Prior a (u::rest)) :
    Heap a u ∧ Prior a rest ∧ (Stable u → ∀ v∈rest, a v.root≤a u.root) := by cases h; exact ⟨‹_›,‹_›,‹_›⟩

theorem RootOrder.prior {a rest} (h : RootOrder a rest) : Prior a rest := by
  induction h with
  | nil => exact .nil
  | cons heap _ bound ih => exact .cons heap ih (fun _ => bound)

theorem Prior.congr {a b rest} (h : Prior a rest) (same : ∀ v∈rest, ∀ i, InTree v i → b i=a i) : Prior b rest := by
  induction h with
  | nil => exact .nil
  | @cons u rest heap _ bound ih =>
    refine .cons (heap.congr (same _ (.head _))) (ih (fun v hv => same v (.tail _ hv))) ?_
    intro stable v hv; rw [same _ (.tail _ hv) _ (rootIn _),same _ (.head _) _ (rootIn _)]
    exact bound stable v hv

theorem Prior.ordered {a rest} (h : Prior a rest) (st : ∀ v∈rest, Stable v) : RootOrder a rest := by
  induction h with
  | nil => exact .nil
  | cons heap _ bound ih =>
    exact .cons heap (ih (fun v hv => st v (.tail _ hv))) (bound (st _ (.head _)))

private theorem stablePrev {u prev : Tree} (positive : 0<u.rank) (gap : u.rank+1<prev.rank) (adj : prev.endIdx=u.start)
    (stable : Stable u) : Stable prev := by
  have recurrence := size_next (u.rank-1)
  rw [show u.rank-1+2=u.rank+1 by omega,show u.rank-1+1=u.rank by omega] at recurrence
  have bound := monoSize (u.rank+1) (prev.rank-1) (by omega)
  have end_ : u.start+size u.rank=u.endIdx := rfl
  unfold Stable at *; omega

private theorem spread {n u rest mask} (f : Forest n u rest mask)
    (spacing : (u::rest).Pairwise (fun a b => a.rank+1<b.rank)) (positive : 0<u.rank) (stable : Stable u) :
    ∀ v∈u::rest, Stable v := by
  induction f with
  | one => simpa using stable
  | @cons u prev rest m f adj lt ih =>
    have gap := List.pairwise_cons.mp spacing
    intro v hv; rcases List.mem_cons.mp hv with rfl|old
    · exact stable
    · exact ih gap.2 (by omega) (stablePrev positive (gap.1 prev (.head _)) adj stable) v old

theorem stableEarlier {u rest mask} (sh : Shape u rest mask)
    (ready : u.endIdx=32000 ∨ (mask % 4≠3 ∧ Stable u)) : ∀ v∈rest, Stable v := by
  cases rest with
  | nil => simp
  | cons prev rest =>
    obtain ⟨m,left,adj,lt,_⟩ := drop sh
    apply spread left.forest sh.spacing (by omega)
    rcases ready with full|⟨sep,stable⟩
    · have end_ : u.start+size u.rank=u.endIdx := rfl
      have cmp := monoSize u.rank (prev.rank-1) (by omega)
      unfold Stable; omega
    · have gap := gapWhenSeparate sh sep
      exact stablePrev (by have := gap.1; omega) (gap.2 prev (.head _)) adj stable

structure BuildOrder (a : Keys) (u : Tree) (rest : List Tree) : Prop where
  children : Children a u
  prior : Prior a rest

theorem leafChildren {a u} (leaf : u.rank≤1) : Children a u := fun br => False.elim (by omega)

theorem newLeafChildren (a : Keys) (u : Tree) : Children a (newLeaf u) := by
  apply leafChildren; unfold newLeaf; simp only; split <;> decide

theorem siftPrior {a u earlier mask last p} (sh : Shape u earlier mask) (path : Path u last p)
    (h : Prior a earlier) : Prior (a ∘ sourceIndex p) earlier := by
  apply h.congr
  intro v hv i hi
  apply congrArg a (sourceOutside (fun mem => ?_))
  have lo := (pathInside path mem).1
  have high := earlierEnd sh.forest v hv; exact (Nat.not_lt_of_ge (Nat.le_trans high lo)) hi.2

theorem buildJoined {a u prev rest mask last p} (sh : Shape u (prev::rest) mask) (path : Path u last p)
    (pre : BuildOrder a u (prev::rest)) (h : Heap (a ∘ sourceIndex p) u)
    (l : (merged u prev).left=prev) (r : (merged u prev).right=u) :
    BuildOrder (a ∘ sourceIndex p) (merged u prev) rest := by
  have old := (siftPrior sh path pre.prior).parts
  refine ⟨fun _ => ?_,old.2.1⟩
  rw [l,r]; exact ⟨old.1,h⟩

theorem buildLeaf {a u rest mask last p} (sh : Shape u rest mask) (path : Path u last p)
    (pre : BuildOrder a u rest) (h : Heap (a ∘ sourceIndex p) u) (early : ¬Stable u) :
    BuildOrder (a ∘ sourceIndex p) (newLeaf u) (u::rest) :=
  ⟨newLeafChildren _ _,.cons h (siftPrior sh path pre.prior) (fun stable => False.elim (early stable))⟩

end ProvableZdr.Llama2c.Qsort
