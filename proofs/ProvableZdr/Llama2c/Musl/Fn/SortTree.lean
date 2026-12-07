import ProvableZdr.Llama2c.Musl.Fn.Leonardo

/-! Index arithmetic for the two subtrees visited by smoothsort's sift and trinkle. -/
namespace ProvableZdr.Llama2c.SortTree

/-- Number of TokenIndex records in one Leonardo tree. Its root is the last record. -/
def size (rank : Nat) := (Leonardo.pair rank).1

theorem size_next (rank : Nat) : size (rank+2) = 1 + size (rank+1) + size rank := rfl

theorem size_pos (rank : Nat) : 0 < size rank := by
  cases rank with
  | zero => decide
  | succ n => cases n with
    | zero => decide
    | succ k => rw [size_next]; omega

structure Tree where
  start : Nat
  rank : Nat

def Tree.endIdx (t : Tree) := t.start + size t.rank
def Tree.root (t : Tree) := t.endIdx - 1
def Tree.left (t : Tree) := Tree.mk t.start (t.rank - 1)
def Tree.right (t : Tree) := Tree.mk (t.start + size (t.rank-1)) (t.rank-2)

theorem Tree.root_inside (t : Tree) : t.start ≤ t.root ∧ t.root < t.endIdx := by
  have := size_pos t.rank
  unfold Tree.root Tree.endIdx; omega

/-- The left and right trees partition all records strictly before the root. -/
theorem Tree.partition (t : Tree) (branch : 2 ≤ t.rank) :
    t.left.start = t.start ∧ t.left.endIdx = t.right.start ∧
      t.right.endIdx = t.root ∧ t.left.root + size t.right.rank + 1 = t.root ∧
      t.right.root + 1 = t.root := by
  obtain ⟨start, n⟩ := t
  cases n with
  | zero => contradiction
  | succ n => cases n with
    | zero => contradiction
    | succ k =>
      change start = start ∧ start + size (k+1) = start + size (k+1) ∧
        (start + size (k+1) + size k = start + size (k+2) - 1) ∧
        (start + size (k+1) - 1 + size k + 1 = start + size (k+2) - 1) ∧
        (start + size (k+1) + size k - 1 + 1 = start + size (k+2) - 1)
      rw [size_next]
      have hl := size_pos (k+1)
      have hr := size_pos k
      omega

theorem Tree.child_bounds (t : Tree) (branch : 2 ≤ t.rank) :
    t.start ≤ t.left.root ∧ t.left.root < t.right.root ∧ t.right.root < t.root ∧
      t.left.rank < t.rank ∧ t.right.rank < t.rank := by
  obtain ⟨start, mid, last, _, _⟩ := t.partition branch
  have l := t.left.root_inside
  have r := t.right.root_inside
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> simp only [Tree.left, Tree.right] <;> omega

/-- The two machine child addresses, before the caller reads either TokenIndex. -/
def cell (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (16*i)

private theorem cell_before (base : BitVec 64) (x y d : Nat) (eq : y+d=x) :
    cell base x - BitVec.ofNat 64 (16*d) = cell base y := by
  subst x
  simp only [cell, Nat.mul_add, BitVec.ofNat_add]
  bv_omega

theorem Tree.addresses (t : Tree) (branch : 2 ≤ t.rank) (base : BitVec 64) :
    cell base t.root + (-16) = cell base t.right.root ∧
      cell base t.root + (-16 - BitVec.ofNat 64 (16*size t.right.rank)) = cell base t.left.root := by
  obtain ⟨_, _, _, left, right⟩ := t.partition branch
  have rightEq := cell_before base t.root t.right.root 1 right
  have leftEq := cell_before base t.root t.left.root (size t.right.rank + 1) (by omega)
  rw [Nat.mul_add, BitVec.ofNat_add] at leftEq
  change cell base t.root - 16 = _ at rightEq
  constructor <;> bv_omega

/-- Indices of a descent never repeat, and the machine's path fits in musl's
113 pointer slots (including cycle's temporary) for every release rank through 21. -/
inductive Path : Tree → Tree → List Nat → Prop where
  | here (root : Tree) : Path root root [root.root]
  | left {t u path} : Path t u path → 2 ≤ u.rank → Path t u.left (u.left.root :: path)
  | right {t u path} : Path t u path → 2 ≤ u.rank → Path t u.right (u.right.root :: path)

theorem Path.bounds {t u path} (p : Path t u path) :
    path.Nodup ∧ (∀ i ∈ path, u.root ≤ i ∧ i ≤ t.root) ∧
      path.length + u.rank ≤ t.rank + 1 := by
  have extend {u v : Tree} {path : List Nat} (p : Path t u path) (last : v.root < u.root)
      (rank : v.rank < u.rank) (ih : path.Nodup ∧ (∀ i ∈ path, u.root ≤ i ∧ i ≤ t.root) ∧
        path.length + u.rank ≤ t.rank + 1) :
      (v.root :: path).Nodup ∧ (∀ i ∈ v.root :: path, v.root ≤ i ∧ i ≤ t.root) ∧
        (v.root :: path).length + v.rank ≤ t.rank + 1 := by
    obtain ⟨unique, bounds, fuel⟩ := ih
    have upper : u.root ≤ t.root := by
      cases path with
      | nil => cases p
      | cons i rest => exact Nat.le_trans (bounds i (.head rest)).1 (bounds i (.head rest)).2
    simp only [List.nodup_cons, List.mem_cons, List.length_cons]
    exact ⟨⟨fun h => (by have := (bounds _ h).1; omega), unique⟩,
      fun i hi => hi.elim (fun e => e ▸ ⟨Nat.le_refl _, by omega⟩)
        (fun h => ⟨Nat.le_trans (Nat.le_of_lt last) (bounds _ h).1, (bounds _ h).2⟩), by omega⟩
  induction p with
  | here => simp [Nat.add_comm]
  | @left u path p branch ih =>
    obtain ⟨_, smaller, last, rank, _⟩ := u.child_bounds branch
    exact extend p (Nat.lt_trans smaller last) rank ih
  | @right u path p branch ih =>
    obtain ⟨_, _, last, _, rank⟩ := u.child_bounds branch
    exact extend p last rank ih

theorem Path.contains {t u path} (p : Path t u path) :
    t.start ≤ u.start ∧ u.endIdx ≤ t.endIdx := by
  induction p with
  | here => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @left u path p branch ih =>
    obtain ⟨start, mid, last, _, _⟩ := u.partition branch
    have r := u.right.root_inside
    have parent := u.root_inside
    omega
  | @right u path p branch ih =>
    obtain ⟨start, mid, last, _, _⟩ := u.partition branch
    have l := u.left.root_inside
    have parent := u.root_inside
    omega

theorem Path.release_capacity {t u path} (p : Path t u path) (rank : t.rank ≤ 21) :
    path.length ≤ 22 ∧ path.length + 1 ≤ 113 := by
  have bound := p.bounds.2.2; omega

end ProvableZdr.Llama2c.SortTree
