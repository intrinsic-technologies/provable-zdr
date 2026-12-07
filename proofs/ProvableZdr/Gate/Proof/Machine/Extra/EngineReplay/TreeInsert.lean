import Std.Data.TreeMap

/-!
# Inserting a present key twice

`Std.TreeMap` equality is structural. Inserting a key that the tree already holds replaces its
value in place, so the second of two inserts at the same key overrides the first.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.TreeInsert
open Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

universe u v
variable {α : Type u} {β : α → Type v}

/-- The value at `k` replaced along its search path; the shape is unchanged. -/
def setAt [Ord α] (k : α) (w : β k) : Impl α β → Impl α β
  | .leaf => .leaf
  | .inner sz k' v' l r =>
    match compare k k' with
    | .lt => .inner sz k' v' (setAt k w l) r
    | .gt => .inner sz k' v' l (setAt k w r)
    | .eq => .inner sz k w l r

theorem size_setAt [Ord α] {k : α} {w : β k} : ∀ {t : Impl α β}, (setAt k w t).size = t.size
  | .leaf => rfl
  | .inner sz k' v' l r => by
    simp only [setAt]
    split <;> rfl

private theorem atRoot_symm {a b : Nat} (h : BalancedAtRoot a b) : BalancedAtRoot b a := by
  unfold BalancedAtRoot at *
  rcases h with h | ⟨h₁, h₂⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h₂, h₁⟩

theorem balanced_setAt [Ord α] {k : α} {w : β k} :
    ∀ {t : Impl α β}, t.Balanced → (setAt k w t).Balanced
  | .leaf, _ => .leaf
  | .inner sz k' v' l r, hb => by
    obtain ⟨hl, hr, root, size⟩ := balanced_inner_iff.mp hb
    simp only [setAt]
    split
    · exact .inner (balanced_setAt hl) hr (by rw [size_setAt]; exact root) (by rw [size_setAt]; exact size)
    · exact .inner hl (balanced_setAt hr) (by rw [size_setAt]; exact root) (by rw [size_setAt]; exact size)
    · exact .inner hl hr root size

private theorem balanceL!_inner [Ord α] {sz} {k : α} {v : β k} {l r : Impl α β}
    (hb : (inner sz k v l r).Balanced) : balanceL! k v l r = inner sz k v l r := by
  obtain ⟨hl, hr, root, _⟩ := balanced_inner_iff.mp hb
  rw [← balanceL_eq_balanceL! (hlb := hl) (hrb := hr) (hlr := Or.inl root), balanceL_eq_balance,
    balance_eq_inner hb]

private theorem balanceR!_inner [Ord α] {sz} {k : α} {v : β k} {l r : Impl α β}
    (hb : (inner sz k v l r).Balanced) : balanceR! k v l r = inner sz k v l r := by
  obtain ⟨hl, hr, root, _⟩ := balanced_inner_iff.mp hb
  rw [← balanceR_eq_balanceR! (hlb := hl) (hrb := hr) (hlr := Or.inl (atRoot_symm root)),
    balanceR_eq_balance, balance_eq_inner hb]

/-- Inserting a present key replaces its value in place. -/
theorem insert!_present [Ord α] {k : α} {w : β k} :
    ∀ {t : Impl α β}, t.Balanced → t.contains k = true → insert! k w t = setAt k w t
  | .leaf, _, c => by simp [Impl.contains] at c
  | .inner sz k' v' l r, hb, c => by
    obtain ⟨hl, hr, root, size⟩ := balanced_inner_iff.mp hb
    simp only [Impl.contains] at c
    simp only [insert!, setAt]
    split
    · next lt =>
      simp only [lt] at c ⊢
      rw [insert!_present hl c]
      have hb' : (inner sz k' v' (setAt k w l) r).Balanced :=
        .inner (balanced_setAt hl) hr (by rw [size_setAt]; exact root) (by rw [size_setAt]; exact size)
      exact balanceL!_inner hb'
    · next gt =>
      simp only [gt] at c ⊢
      rw [insert!_present hr c]
      have hb' : (inner sz k' v' l (setAt k w r)).Balanced :=
        .inner hl (balanced_setAt hr) (by rw [size_setAt]; exact root) (by rw [size_setAt]; exact size)
      exact balanceR!_inner hb'
    · next eq => simp only [eq]

theorem setAt_setAt [Ord α] {k : α} {v w : β k} (self : compare k k = .eq) :
    ∀ {t : Impl α β}, setAt k w (setAt k v t) = setAt k w t
  | .leaf => rfl
  | .inner sz k' v' l r => by
    simp only [setAt]
    split
    · next lt => simp only [setAt, lt, setAt_setAt self]
    · next gt => simp only [setAt, gt, setAt_setAt self]
    · simp only [setAt, self]

theorem contains_setAt [Ord α] {k : α} {w : β k} (self : compare k k = .eq) :
    ∀ {t : Impl α β}, (setAt k w t).contains k = t.contains k
  | .leaf => rfl
  | .inner sz k' v' l r => by
    simp only [setAt]
    split
    · next lt => simp only [Impl.contains, lt, contains_setAt self]
    · next gt => simp only [Impl.contains, gt, contains_setAt self]
    · next eq => simp only [Impl.contains, eq, self]

/-- The second insert at a key the tree already holds overrides the first. -/
theorem insert_insert [Ord α] {k : α} {v w : β k} (self : compare k k = .eq) {t : Impl α β}
    (bal : t.Balanced) (c : t.contains k = true) {h₁ h₂ h₃} :
    (Impl.insert k w (Impl.insert k v t h₁).impl h₂).impl = (Impl.insert k w t h₃).impl := by
  rw [insert_eq_insert!, insert_eq_insert!, insert_eq_insert!, insert!_present bal c,
    insert!_present (balanced_setAt bal) ((contains_setAt self).trans c), setAt_setAt self,
    insert!_present bal c]

/-- The second insert at a key the map already holds overrides the first. The two maps are
equal as trees, not only extensionally. -/
theorem insert_insert_of_mem {β : Type} {t : Std.TreeMap Nat β compare} {k : Nat} {v w : β}
    (mem : k ∈ t) : (t.insert k v).insert k w = t.insert k w := by
  obtain ⟨⟨t, wf⟩⟩ := t
  have bal : t.Balanced := wf.balanced
  have c : t.contains k = true := mem
  have self : compare k k = .eq := Nat.compare_eq_eq.mpr rfl
  simp only [Std.TreeMap.insert, Std.DTreeMap.insert]
  congr 2
  exact insert_insert self bal c

end ProvableZdr.Gate.Proof.Extra.EngineReplay.TreeInsert
