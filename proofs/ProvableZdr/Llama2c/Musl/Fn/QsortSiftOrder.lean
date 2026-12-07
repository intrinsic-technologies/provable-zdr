import ProvableZdr.Llama2c.Musl.Fn.QsortOrderPath

namespace ProvableZdr.Llama2c.Qsort
open SortTree

private theorem decision {t u child} (go : Sift.GoesTo t u child) :
    (child=u.left ∧ t.words u.right.root≤t.words u.left.root ∧ t.words t.root.root≤t.words u.left.root) ∨
    (child=u.right ∧ t.words u.left.root≤t.words u.right.root ∧ t.words t.root.root≤t.words u.right.root) := by
  obtain ⟨_,larger,choose⟩ := go
  split at choose
  · rename_i lt
    have le := List.le_of_lt (show t.words u.left.root<t.words u.right.root from lt)
    exact .inr ⟨choose,le,larger.elim (fun h => List.le_trans (List.le_of_lt h) le) List.le_of_lt⟩
  · rename_i le
    exact .inl ⟨choose,le,larger.elim List.le_of_lt (fun h => List.le_trans (List.le_of_lt h) le)⟩

private theorem endIn {t u last} (d : Sift.Descent t u last) : InTree u last.root := by
  induction d with
  | stop => exact rootIn _
  | next go _ ih =>
    rcases decision go with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact leftIn go.1 ih
    · exact rightIn go.1 ih

private theorem stopAt {t u} (d : Sift.Descent t u u) : Sift.Stop t u := by
  cases d with
  | stop end_ => exact end_
  | next go rest =>
    have inside := endIn rest
    rcases decision go with ⟨rfl,_,_⟩|⟨rfl,_,_⟩
    · exact False.elim ((Nat.lt_irrefl _) (leftBelow go.1 inside))
    · exact False.elim ((Nat.lt_irrefl _) (rightBelow go.1 inside))

private theorem childDecision {t u child other last} (bch : 2≤u.rank) (inside : InTree child last.root)
    (edge : (child=u.left ∧ other=u.right) ∨ (child=u.right ∧ other=u.left))
    (d : Sift.Descent t u last) :
    Sift.Descent t child last ∧ t.words other.root≤t.words child.root ∧ t.words t.root.root≤t.words child.root := by
  cases d with
  | stop _ =>
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim ((Nat.lt_irrefl _) (leftBelow bch inside))
    · exact False.elim ((Nat.lt_irrefl _) (rightBelow bch inside))
  | next go d =>
    have hd := endIn d
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases decision go with ⟨rfl,le,key⟩|⟨rfl,le,key⟩
    · exact ⟨d,le,key⟩
    · exact False.elim (leftRightDisjoint bch inside hd)
    · exact False.elim (leftRightDisjoint bch hd inside)
    · exact ⟨d,le,key⟩

theorem trailRootBound {u last xs a b carry limit} (trail : Trail u last xs) (along : Along a b carry xs)
    (lim : carry≤limit) (child : 2≤u.rank → a u.left.root≤limit ∧ a u.right.root≤limit) : b u.root≤limit := by
  cases trail with
  | stop _ => exact along.1 ▸ lim
  | left bch rest =>
    obtain ⟨ys,eq⟩ := rest.head
    subst_vars
    exact along.1 ▸ (child bch).1
  | right bch rest =>
    obtain ⟨ys,eq⟩ := rest.head
    subst_vars
    exact along.1 ▸ (child bch).2

private def SiftTop (a b : Keys) (carry : List UInt8) (u : Tree) : Prop :=
  Heap b u ∧ carry≤b u.root ∧ (2≤u.rank → a u.left.root≤b u.root ∧ a u.right.root≤b u.root)

private theorem branchOrder {t : Sift.Table} {u child other last xs b} (br : 2≤u.rank)
    (edge : (child=u.left ∧ other=u.right) ∨ (child=u.right ∧ other=u.left))
    (trail : Trail child last xs) (along : Along t.words b (t.words t.root.root) (u.root::xs))
    (kept : ∀ i, InTree u i → i ∉ u.root::xs → b i=t.words i)
    (children : Children t.words u) (descent : Sift.Descent t u last)
    (ih : Sift.Descent t child last → Children t.words child →
      (∀ i, InTree child i → i ∉ xs → b i=t.words i) → SiftTop t.words b (t.words t.root.root) child) :
    SiftTop t.words b (t.words t.root.root) u := by
  obtain ⟨step,otherLe,keyLe⟩ := childDecision br trail.finalIn edge descent
  obtain ⟨l,r⟩ := children br
  have geometry : (∀ i, InTree child i → InTree u i ∧ i<u.root) ∧
      (∀ i, InTree other i → InTree u i ∧ i<u.root ∧ ¬ InTree child i) ∧
      Heap t.words child ∧ Heap t.words other := by
    rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨fun _ h => ⟨leftIn br h,leftBelow br h⟩,
        fun _ h => ⟨rightIn br h,rightBelow br h,fun x => leftRightDisjoint br x h⟩,l,r⟩
    · exact ⟨fun _ h => ⟨rightIn br h,rightBelow br h⟩,
        fun _ h => ⟨leftIn br h,leftBelow br h,leftRightDisjoint br h⟩,r,l⟩
  obtain ⟨childGeom,otherGeom,oldChild,oldOther⟩ := geometry
  have same : ∀ i, InTree other i → b i=t.words i := by
    intro i hi
    obtain ⟨mem,below,apart⟩ := otherGeom i hi
    exact kept _ mem (fun h => (List.mem_cons.mp h).elim (Nat.ne_of_lt below) (fun h => apart (trail.inside _ h)))
  have sub := ih step oldChild.children (fun i hi off => kept _ (childGeom _ hi).1
    (fun h => (List.mem_cons.mp h).elim (Nat.ne_of_lt (childGeom _ hi).2) off))
  have bound := trailRootBound trail along.2 keyLe (fun br =>
    ⟨oldChild.top (leftIn br (rootIn _)),oldChild.top (rightIn br (rootIn _))⟩)
  obtain ⟨ys,eq⟩ := trail.head
  have copied : b u.root=t.words child.root := by simpa only [eq,List.head?_cons,Option.map_some,Option.getD_some] using along.1
  have otherBound : b other.root≤b u.root := by rw [copied,same _ (rootIn _)]; exact otherLe
  rw [←copied] at bound keyLe otherLe
  have oldRoot : t.words child.root≤b u.root := by rw [copied]; exact List.le_refl _
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨.branch br sub.1 (oldOther.congr same) bound otherBound,keyLe,fun _ => ⟨oldRoot,otherLe⟩⟩
  · exact ⟨.branch br (oldOther.congr same) sub.1 otherBound bound,keyLe,fun _ => ⟨otherLe,oldRoot⟩⟩

private theorem orderedTrail {t : Sift.Table} {u last xs b} (trail : Trail u last xs)
    (along : Along t.words b (t.words t.root.root) xs) (descent : Sift.Descent t u last)
    (children : Children t.words u) (kept : ∀ i, InTree u i → i ∉ xs → b i=t.words i) :
    SiftTop t.words b (t.words t.root.root) u := by
  induction trail with
  | stop u =>
    have root : b u.root=t.words t.root.root := along.1
    have below (br : 2≤u.rank) := children br
    have lim (br : 2≤u.rank) : t.words u.left.root≤b u.root ∧ t.words u.right.root≤b u.root := by
      rw [root]; rcases stopAt descent with small|both
      · omega
      · exact both
    have left (br : 2≤u.rank) (i) (hi : InTree u.left i) := kept i (leftIn br hi)
      (fun h => Nat.ne_of_lt (leftBelow br hi) (List.mem_singleton.mp h))
    have right (br : 2≤u.rank) (i) (hi : InTree u.right i) := kept i (rightIn br hi)
      (fun h => Nat.ne_of_lt (rightBelow br hi) (List.mem_singleton.mp h))
    refine ⟨Children.make (fun br => ⟨(below br).1.congr (left br),(below br).2.congr (right br)⟩) ?_,
      root ▸ List.le_refl _,lim⟩
    intro br
    rw [left br _ (rootIn _),right br _ (rootIn _)]; exact lim br
  | left br trail ih => exact branchOrder br (.inl ⟨rfl,rfl⟩) trail along kept children descent (ih along.2)
  | right br trail ih => exact branchOrder br (.inr ⟨rfl,rfl⟩) trail along kept children descent (ih along.2)

/-- The actual comparator decisions and the record rotation performed by sift
establish a max-heap and place an upper bound for both old child roots at its root. -/
theorem siftHeap {t : Sift.Table} {last p} (path : Path t.root last p) (descent : Sift.Descent t t.root last)
    (children : Children t.words t.root) :
    Heap (t.words ∘ sourceIndex p) t.root ∧ t.words t.root.root≤(t.words ∘ sourceIndex p) t.root.root ∧
    (2≤t.root.rank → t.words t.root.left.root≤(t.words ∘ sourceIndex p) t.root.root ∧
      t.words t.root.right.root≤(t.words ∘ sourceIndex p) t.root.root) := by
  have trail := trailOfPath path
  have along := alongRotation (a := t.words) path.bounds.1
  obtain ⟨xs,head⟩ := trail.head
  have root : Sift.pathIndex p 0=t.root.root := by simp [Sift.pathIndex,head]
  rw [root] at along
  exact orderedTrail trail along descent children fun i _ off =>
    congrArg t.words (sourceOutside (fun hi => off (List.mem_reverse.mpr hi)))

end ProvableZdr.Llama2c.Qsort
