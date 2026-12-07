import ProvableZdr.Llama2c.Musl.Fn.QsortRootOrder

namespace ProvableZdr.Llama2c.Qsort
open SortTree

/-- Upper bounds that suffice to bound the root after moving the carried key
and completing the optional sift on one Leonardo tree. -/
def TopBound (a : Keys) (carry : List UInt8) (u : Tree) (limit : List UInt8) :=
  carry≤limit ∧ (2≤u.rank → a u.left.root≤limit ∧ a u.right.root≤limit)

structure Terminal (a b : Keys) (carry : List UInt8) (u : Tree) : Prop where
  heap : Children a u → Heap b u
  carryLe : carry≤b u.root
  childLe : 2≤u.rank → a u.left.root≤b u.root ∧ a u.right.root≤b u.root
  upper : ∀ lim, TopBound a carry u lim → b u.root≤lim

theorem haltOrder {t u trust rest b} (halt : Trinkle.Halt t u trust rest)
    (term : Terminal t.words b (t.words t.root.root) u) (ordered : RootOrder t.words rest) :
    ∀ v ∈ rest, t.words v.root≤b u.root := by
  have head {v prev rest} (h : RootOrder t.words (prev::rest)) (mem : v∈prev::rest)
      (le : t.words prev.root≤b u.root) : t.words v.root≤b u.root := by
    rcases List.mem_cons.mp mem with rfl|old
    · exact le
    · exact List.le_trans (h.parts.2.2 v old) le
  cases halt with
  | empty => simp
  | @key prev rest lose =>
    have le : t.words prev.root≤t.words t.root.root := by
      intro lt
      exact lose ⟨List.le_of_lt lt,fun eq => List.lt_irrefl _ (eq ▸ lt)⟩
    exact fun _ mem => head ordered mem (List.le_trans le term.carryLe)
  | right _ br le => exact fun _ mem => head ordered mem (List.le_trans le (term.childLe br).2)
  | left _ br le => exact fun _ mem => head ordered mem (List.le_trans le (term.childLe br).1)

/-- Induction over the predecessor decisions. The first rotation moves the
next predecessor into each visited root. Only the terminal tree may be sifted. -/
theorem visitOrder {t u rest trust last tail xs rotated b} (vis : Visit t u rest trust last tail xs)
    (move : Along t.words rotated (t.words t.root.root) xs)
    (off : ∀ i, i<u.endIdx → i ∉ xs → ¬ InTree last i → b i=t.words i)
    (outside : ∀ i, ¬ InTree last i → b i=rotated i) (term : Terminal t.words b (t.words t.root.root) last)
    {n mask} (forest : Forest n u rest mask) (children : Children t.words u)
    (trusted : trust=true → Heap t.words u ∧ t.words u.root=t.words t.root.root)
    (older : RootOrder t.words rest) :
    RootOrder b (u::rest) ∧ ∀ limit, TopBound t.words (t.words t.root.root) u limit →
      (∀ v ∈ rest, t.words v.root≤limit) → b u.root≤limit := by
  induction vis generalizing mask with
  | @stop u rest trust why =>
    have same (v) (hv : v∈rest) (i) (hi : InTree v i) : b i=t.words i := by
      have end_ := earlierEnd forest v hv
      have root := u.root_inside
      unfold InTree at hi
      exact off i (by omega) (by simp only [List.mem_singleton]; omega) (fun h => by unfold InTree at h; omega)
    refine ⟨.cons (term.heap children) (older.congr same) ?_,fun lim bound _ => term.upper lim bound⟩
    intro v hv; rw [same _ hv _ (rootIn _)]; exact haltOrder why term older v hv
  | @move u prev rest trust last tail xs adj go tr ih =>
    obtain ⟨heap,ordered,dominates⟩ := older.parts
    have ru := u.root_inside
    have end_ := tr.range.1
    have tailBound := tr.range.2
    have geo : ∀ i, InTree u i → ¬ InTree last i := by
      intro i h h'; unfold InTree at *; omega
    have same (i) (inside : InTree u i) (ne : i≠u.root) : b i=t.words i := by
      apply off i inside.2 _ (geo i inside)
      intro h
      rcases List.mem_cons.mp h with eq|mem
      · exact ne eq
      · have := tailBound _ mem; unfold InTree at inside; omega
    have copied : b u.root=t.words prev.root := by
      obtain ⟨ys,eq⟩ := tr.head
      rw [outside _ (geo _ (rootIn _))]
      simpa only [eq,List.head?_cons,Option.map_some,Option.getD_some] using move.1
    have keyLe : t.words t.root.root≤t.words prev.root := go.1.1
    have childrenLe (br : 2≤u.rank) : t.words u.left.root≤t.words prev.root ∧ t.words u.right.root≤t.words prev.root := by
      rcases go.2 with trust|small|⟨right,left⟩
      · obtain ⟨h,eq⟩ := trusted trust
        rw [←eq] at keyLe
        exact ⟨List.le_trans (h.top (leftIn br (rootIn _))) keyLe,List.le_trans (h.top (rightIn br (rootIn _))) keyLe⟩
      · omega
      · exact ⟨List.le_of_lt left,List.le_of_lt right⟩
    have l (br : 2≤u.rank) (i) (hi : InTree u.left i) := same i (leftIn br hi) (Nat.ne_of_lt (leftBelow br hi))
    have r (br : 2≤u.rank) (i) (hi : InTree u.right i) := same i (rightIn br hi) (Nat.ne_of_lt (rightBelow br hi))
    have h : Heap b u := by
      apply Children.make (fun br => ⟨(children br).1.congr (l br),(children br).2.congr (r br)⟩)
      intro br; rw [copied,l br _ (rootIn _),r br _ (rootIn _)]; exact childrenLe br
    cases forest with
    | cons prevForest _ _ =>
      obtain ⟨after,upper⟩ := ih move.2 (fun i low absent far => off i (by omega)
        (fun h => (List.mem_cons.mp h).elim (by omega) absent) far) outside term prevForest heap.children (by simp) ordered
      have le := upper (t.words prev.root) ⟨keyLe,fun br => ⟨heap.top (leftIn br (rootIn _)),heap.top (rightIn br (rootIn _))⟩⟩ dominates
      rw [←copied] at le
      refine ⟨.cons h after ?_,fun lim _ dom => copied ▸ dom _ (.head _)⟩
      intro v hv; rcases List.mem_cons.mp hv with rfl|mem
      · exact le
      · exact List.le_trans (after.parts.2.2 v mem) le

end ProvableZdr.Llama2c.Qsort
