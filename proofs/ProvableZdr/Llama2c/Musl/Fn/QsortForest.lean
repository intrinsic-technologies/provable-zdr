import ProvableZdr.Llama2c.Musl.Fn.SortForest

namespace ProvableZdr.Llama2c.Qsort
open SortTree

def leftEdge : Tree → List Tree → Nat
  | u,[] => u.start
  | _,prev::rest => leftEdge prev rest

/-- The two smallest ranks may be consecutive. All ranks beyond the first
are spaced by at least two. A rank-zero tree always follows rank one in memory. -/
structure Shape (u : Tree) (earlier : List Tree) (mask : Nat) : Prop where
  forest : Forest 21 u earlier mask
  spacing : earlier.Pairwise (fun a b => a.rank+1<b.rank)
  origin : leftEdge u earlier=0
  zero : u.rank=0 → ∃ prev rest, earlier=prev::rest ∧ prev.rank=1

theorem seed : Shape ⟨0,1⟩ [] 1 := ⟨.one _ (by decide),.nil,rfl,by intro h; cases h⟩

theorem ranks {limit u earlier mask} (f : Forest limit u earlier mask) : ∀ prev ∈ earlier, u.rank<prev.rank := by
  induction f with
  | one _ _ => simp
  | @cons u prev rest m f adjacent lt ih =>
    intro v hv; rcases List.mem_cons.mp hv with rfl | old
    · exact lt
    · exact Nat.lt_trans lt (ih _ old)

theorem monoSize (i j : Nat) (h : i ≤ j) : size i ≤ size j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    apply Nat.le_trans ih
    cases k with
    | zero => decide
    | succ k => rw [size_next]; omega

theorem fitsRank (u : Tree) (bound : u.endIdx ≤ 32000) : u.rank < 21 := by
  apply Classical.byContradiction
  intro small
  have large : 21 ≤ u.rank := by omega
  have cmp := monoSize 21 u.rank large
  have val : size 21=35421 := by decide +kernel
  unfold Tree.endIdx at bound; omega

theorem maskFits {u earlier mask} (sh : Shape u earlier mask) : mask<2^22 := by
  obtain ⟨small,_,less,_⟩ := sh.forest.bits
  exact Nat.lt_of_lt_of_le less (Nat.pow_le_pow_right (by decide) (by omega : 21+1-u.rank ≤ 22))

theorem adjacentBit {u earlier mask} (sh : Shape u earlier mask) :
    mask % 4=3 ↔ ∃ prev rest, earlier=prev::rest ∧ prev.rank=u.rank+1 := by
  cases sh.forest with
  | one t small => simp
  | @cons u prev rest m f adj lt =>
    have odd := Nat.mod_two_eq_one_iff_testBit_zero.mpr f.bits.2.1
    have pair : (∃ q xs, prev::rest=q::xs ∧ q.rank=u.rank+1) ↔ prev.rank=u.rank+1 := by
      constructor
      · rintro ⟨q,xs,eq,rank⟩; cases eq; exact rank
      · exact fun rank => ⟨prev,rest,rfl,rank⟩
    rw [pair]
    by_cases consecutive : prev.rank=u.rank+1
    · have gap : prev.rank-u.rank=1 := by omega
      rw [gap]; simp only [Nat.pow_one]; omega
    · have gap : prev.rank-u.rank=2+(prev.rank-u.rank-2) := by omega
      rw [gap,Nat.pow_add,Nat.mul_assoc]; change (4*(_*m)+1) % 4=3 ↔ _; omega

/-- The pair of trees which receive the two trusted trinkle calls when a
non-leaf root is removed. These are the masks before and after reinserting its right child. -/
theorem split {u earlier mask} (sh : Shape u earlier mask) (branch : 2 ≤ u.rank) :
    let m := 2*(mask-1)+1
    Shape u.left earlier m ∧ Shape u.right (u.left::earlier) (2*m+1) := by
  have leftRank : u.left.rank=u.rank-1 := rfl
  have rightRank : u.right.rank=u.rank-2 := rfl
  obtain ⟨same,join,atRoot,_,_⟩ := u.partition branch
  have lf : Forest 21 u.left earlier (2*(mask-1)+1) := by
    cases sh.forest with
    | one _ small => exact .one _ (by omega)
    | @cons u prev rest m f adj lt =>
      have gap : prev.rank-u.left.rank = 1+(prev.rank-u.rank) := by omega
      have next := Forest.cons (t:=u.left) f (adj.trans same.symm) (by omega : u.left.rank<prev.rank)
      rw [gap,Nat.pow_add,Nat.pow_one,Nat.mul_assoc] at next
      simpa only [Nat.add_sub_cancel] using next
  have edge : leftEdge u.left earlier=0 := by
    cases earlier <;> first | exact same.trans sh.origin | exact sh.origin
  have left : Shape u.left earlier (2*(mask-1)+1) := ⟨lf,sh.spacing,edge,by intro h; omega⟩
  have rf := Forest.cons (t:=u.right) lf join (by omega : u.right.rank<u.left.rank)
  rw [show u.left.rank-u.right.rank=1 by omega,Nat.pow_one] at rf
  refine ⟨left,⟨rf,List.pairwise_cons.mpr ⟨?_,sh.spacing⟩,edge,?_⟩⟩
  · intro b h; have := ranks sh.forest b h; omega
  · intro zr; exact ⟨u.left,earlier,rfl,by omega⟩

/-- Remove a singleton tree. The next tree is exactly the one selected by BSF. -/
theorem drop {u prev rest mask} (sh : Shape u (prev::rest) mask) :
    ∃ nextMask, Shape prev rest nextMask ∧ prev.endIdx=u.start ∧ u.rank<prev.rank ∧
      mask=2^(prev.rank-u.rank)*nextMask+1 := by
  cases sh.forest with
  | cons f adj lt =>
    exact ⟨_,⟨f,(List.pairwise_cons.mp sh.spacing).2,sh.origin,by intro eq; omega⟩,adj,lt,rfl⟩

/-- A single remaining leaf must have rank one. It occupies exactly record zero. -/
theorem terminal {u mask} (sh : Shape u [] mask) (leaf : u.rank ≤ 1) :
    u.start=0 ∧ u.rank=1 ∧ u.endIdx=1 ∧ mask=1 := by
  have start : u.start=0 := sh.origin
  have nz : u.rank≠0 := by intro eq; obtain ⟨_,_,h,_⟩ := sh.zero eq; contradiction
  have one : u.rank=1 := by omega
  cases sh.forest with
  | one _ _ => exact ⟨start,one,by simp [Tree.endIdx,start,one]; decide,rfl⟩

end ProvableZdr.Llama2c.Qsort
