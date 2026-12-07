import ProvableZdr.Llama2c.Musl.Fn.QsortTrinkleOrder
import ProvableZdr.Llama2c.Musl.Fn.TrinkleCall

namespace ProvableZdr.Llama2c.Qsort
open SortTree

theorem Visit.endKey {a b carry t u rest trust last tail xs}
    (vis : Visit t u rest trust last tail xs) (along : Along a b carry xs) : b last.root=carry := by
  induction vis with
  | stop => exact along.1
  | move _ _ _ ih => exact ih along.2

theorem Visit.children {t u rest trust last tail xs} (v : Visit t u rest trust last tail xs)
    (h : Children t.words u) (older : RootOrder t.words rest) : Children t.words last := by
  induction v with
  | stop => exact h
  | move _ _ _ ih => exact ih older.parts.1.children older.parts.2.1

theorem pathInside {u leaf p i} (path : Path u leaf p) (hi : i∈p) : InTree u i :=
  (trailOfPath path).inside i (List.mem_reverse.mpr hi)

theorem sourceTree {u leaf p i} (path : Path u leaf p) (hi : InTree u i) : InTree u (sourceIndex p i) := by
  by_cases mem : i∈p
  · exact pathInside path (sourceMem mem)
  · rw [sourceOutside mem]; exact hi

/-- On entry to the tail sift, the last predecessor contains the original
root record. All other keys of its Leonardo tree still have their original values. -/
theorem afterTailSift {rc : Trinkle.TrinkleCall} {u leaf p q v mid} (tree : Path u leaf q)
    (walk : Sift.Descent (rc.siftCall u v mid).table u leaf)
    (ends : (rc.words ∘ sourceIndex p) u.root=rc.words rc.root.root)
    (ge : ∀ i ∈ p, u.root≤i) (children : Children rc.words u) :
    Terminal rc.words ((rc.words ∘ sourceIndex p) ∘ sourceIndex q) (rc.words rc.root.root) u := by
  let sc := (rc.siftCall u v mid).table
  have childKeys {i} (ne : i≠u.root) : sc.words i=rc.words i := by
    change rc.words (if i=u.root then _ else _)=_; simp only [ne,↓reduceIte]
  have key : sc.words u.root=rc.words rc.root.root := by
    change rc.words (if u.root=u.root then _ else _)=_; simp only [↓reduceIte]
  have agree (i) (inside : InTree u i) : (rc.words ∘ sourceIndex p) i=sc.words i := by
    by_cases eq : i=u.root
    · subst i; exact ends.trans key.symm
    · have bound : i<u.root := by have r : u.root=u.endIdx-1 := rfl; unfold InTree at inside; omega
      exact (congrArg rc.words (sourceOutside (fun mem => (Nat.not_le_of_gt bound) (ge _ mem)))).trans (childKeys eq).symm
  have lx {i} (br : 2≤u.rank) (hi : InTree u.left i) := childKeys (Nat.ne_of_lt (leftBelow br hi))
  have rx {i} (br : 2≤u.rank) (hi : InTree u.right i) := childKeys (Nat.ne_of_lt (rightBelow br hi))
  have pre : Children sc.words u := fun br =>
    ⟨(children br).1.congr (fun _ h => lx br h),(children br).2.congr (fun _ h => rx br h)⟩
  have out (i) (hi : InTree u i) := agree (sourceIndex q i) (sourceTree tree hi)
  obtain ⟨heap,le,dom⟩ := siftHeap tree walk pre
  have root := out _ (rootIn u)
  change (rc.words ∘ sourceIndex p) (sourceIndex q u.root)=sc.words (sourceIndex q u.root) at root
  change sc.words u.root≤sc.words (sourceIndex q u.root) at le
  refine ⟨fun _ => heap.congr out,?_,?_,?_⟩
  · exact key ▸ root ▸ le
  · intro br; obtain ⟨l,r⟩ := dom br
    change sc.words u.left.root≤sc.words (sourceIndex q u.root) at l
    change sc.words u.right.root≤sc.words (sourceIndex q u.root) at r
    rw [lx br (rootIn _)] at l; rw [rx br (rootIn _)] at r
    exact root ▸ ⟨l,r⟩
  · intro limit bound
    have tr := trailOfPath tree
    have along := alongRotation (a:=sc.words) tree.bounds.1
    obtain ⟨xs,eq⟩ := tr.head
    have first : Sift.pathIndex q 0=u.root := by simp [Sift.pathIndex,eq]
    rw [first,key] at along
    have cap := trailRootBound tr along bound.1 (fun br => by
      rw [lx br (rootIn _),rx br (rootIn _)]; exact bound.2 br)
    exact root ▸ cap

end ProvableZdr.Llama2c.Qsort
