import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Base

/-! # A kernel-cheap lookup for the register rows

`RegTree` is a binary search tree of register rows keyed by `pc - 0x400000`; `RegTree.find?`
walks one path (about 13 nodes for the 4,815 rows), comparing `Nat` literals, so a `decide +kernel`
check can call it for every PC it needs. The tree literal is generated
(`RegRows/Tree.lean`, `tools/gate/census/genregs.py`); `Regs.lean` checks it against the rows.

Only soundness of `find?` is generic here: a hit is a node of the tree
(`mem_rows_of_find?`), whatever the order of the keys. `merges a b c` is a linear check that every entry of `c` is in
`a` or `b` (`mem_of_merges`); `Regs.lean` uses it to show that every node of the tree is a row of
`regRows`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.RegRows

/-- A binary search tree of register rows, keyed by `pc - 0x400000`. -/
inductive RegTree where
  | leaf
  | node (left : RegTree) (key : Nat) (regs : List X86.Syntax.Reg) (right : RegTree)

namespace RegTree

/-- The registers stored under `key`, searching one path of the tree. Bool tests on `Nat`
(`Nat.ble`, `Nat.beq`) rather than `Decidable` instances: about twice as fast in the kernel. -/
def find? : RegTree → Nat → Option (List X86.Syntax.Reg)
  | leaf, _ => none
  | node l key regs r, k =>
    match Nat.ble k key with
    | false => r.find? k
    | true =>
      match Nat.beq k key with
      | true => some regs
      | false => l.find? k

/-- The nodes in order, with the key shifted back to a PC, in front of `acc`. -/
def rowsFrom : RegTree → List (Nat × List X86.Syntax.Reg) → List (Nat × List X86.Syntax.Reg)
  | leaf, acc => acc
  | node l key regs r, acc => rowsFrom l ((key + 0x400000, regs) :: rowsFrom r acc)

/-- The nodes of the tree as rows `(pc, regs)`, in order. -/
def rows (t : RegTree) : List (Nat × List X86.Syntax.Reg) := t.rowsFrom []

theorem mem_rowsFrom_of_mem {p : Nat × List X86.Syntax.Reg} :
    ∀ (t : RegTree) {acc : List (Nat × List X86.Syntax.Reg)}, p ∈ acc → p ∈ t.rowsFrom acc
  | leaf, _, h => h
  | node l _ _ r, _, h =>
    mem_rowsFrom_of_mem l (List.mem_cons_of_mem _ (mem_rowsFrom_of_mem r h))

theorem mem_rowsFrom_of_find? {k : Nat} {regs : List X86.Syntax.Reg} :
    ∀ (t : RegTree) (acc : List (Nat × List X86.Syntax.Reg)), t.find? k = some regs →
      (k + 0x400000, regs) ∈ t.rowsFrom acc
  | leaf, _, h => by cases h
  | node l key v r, acc, h => by
    simp only [find?] at h
    simp only [rowsFrom]
    split at h
    · exact mem_rowsFrom_of_mem l (List.mem_cons_of_mem _ (mem_rowsFrom_of_find? r acc h))
    · split at h
      · next hk =>
        cases h
        rw [Nat.eq_of_beq_eq_true hk]
        exact mem_rowsFrom_of_mem l List.mem_cons_self
      · exact mem_rowsFrom_of_find? l _ h

/-- A hit of `find?` is a node of the tree. -/
theorem mem_rows_of_find? {t : RegTree} {k : Nat} {regs : List X86.Syntax.Reg}
    (h : t.find? k = some regs) : (k + 0x400000, regs) ∈ t.rows :=
  mem_rowsFrom_of_find? t [] h

end RegTree

/-- `merges a b c`: `c` is `b` in order with entries of `a` inserted anywhere. A linear check
when `a` is short: an entry of `c` either is the next entry of `b` or is looked up in `a`. -/
def merges {α : Type} [DecidableEq α] (a : List α) : List α → List α → Bool
  | [], [] => true
  | _ :: _, [] => false
  | [], z :: zs => decide (z ∈ a) && merges a [] zs
  | y :: ys, z :: zs => if y = z then merges a ys zs else decide (z ∈ a) && merges a (y :: ys) zs

theorem mem_of_merges {α : Type} [DecidableEq α] {a : List α} :
    ∀ {b c : List α}, merges a b c = true → ∀ p ∈ c, p ∈ a ∨ p ∈ b
  | _, [], _, _, hp => by cases hp
  | [], z :: zs, h, p, hp => by
    simp only [merges, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inl h.1
    · exact mem_of_merges h.2 p hp
  | y :: ys, z :: zs, h, p, hp => by
    simp only [merges] at h
    split at h
    · next hy =>
      subst hy
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr List.mem_cons_self
      · rcases mem_of_merges h p hp with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl h.1
      · exact mem_of_merges h.2 p hp

end ProvableZdr.Gate.Proof.Sub.Kept.RegRows
