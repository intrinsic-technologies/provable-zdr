import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Main
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The functions containing the instructions of a counted path. The target
    of its last instruction may be a callee outside that list. -/
inductive ScopedSteps (img : Image KernelData) (names : List Sym) : Nat → Thread KernelData → Thread KernelData → Prop where
  | zero (t) : ScopedSteps img names 0 t t
  | next {k t u v} : t.fn∈names → t.step img=.next u → ScopedSteps img names k u v → ScopedSteps img names (k+1) t v

theorem ScopedSteps.steps {img names k a b} (p : ScopedSteps img names k a b) : StepsN img k a b := by
  induction p with
  | zero => exact .zero _
  | next _ hs _ ih => exact .succ hs ih

theorem ScopedSteps.trans {img names n m a b c} (p : ScopedSteps img names n a b) (q : ScopedSteps img names m b c) :
    ScopedSteps img names (n+m) a c := by
  induction p with
  | zero => simpa using q
  | next fn hs _ ih => rw [Nat.succ_add]; exact .next fn hs (ih q)

/-- Before a block's final instruction an ordinary step increments the
    instruction index and stays in the same block. This recovers the function
    at every proper prefix of a checked block path. -/
theorem ScopedSteps.ofCount {img names k a b} (p : StepsN img k a b) {F}
    (fn : img.func a.fn=some F) (bound : k≤max 1 ((F.counts a.label).length-a.index)) (name : a.fn∈names) :
    ScopedSteps img names k a b := by
  induction p with
  | zero => exact .zero _
  | @succ n t u v hs tail ih =>
    apply ScopedSteps.next name hs
    cases n with
    | zero => cases tail; exact .zero _
    | succ j =>
      have mid : t.index+1<(F.counts t.label).length := by omega
      rw [Thread.step_inside fn mid] at hs
      split at hs <;> cases hs
      apply ih fn _ name
      change j+1≤max 1 ((F.counts t.label).length-(t.index+1))
      omega

theorem ScopedSteps.append {img names n t u} (p : ScopedSteps img names n t u) (frames : List (Frame KernelData)) :
    ScopedSteps img names n (t.withStack (t.stack++frames)) (u.withStack (u.stack++frames)) := by
  induction p with
  | zero => exact .zero _
  | next fn step _ ih => exact .next fn (Thread.step_append_next step frames) ih

abbrev ScopedLe (img : Image KernelData) (names : List Sym) (n : Nat) (t u : Thread KernelData) :=
  ∃ k, k≤n ∧ ScopedSteps img names k t u

theorem ScopedLe.steps {img names n t u} (h : ScopedLe img names n t u) : StepsLe img n t u := by
  obtain ⟨k,le,path⟩ := h; exact ⟨k,le,path.steps⟩

/-- A bounded path ending within the current block records its executing function. -/
theorem ScopedLe.ofBound {img names n t u F} (path : StepsLe img n t u)
    (lookup : img.func t.fn=some F) (cap : n≤max 1 ((F.counts t.label).length-t.index)) (member : t.fn∈names) :
    ScopedLe img names n t u := by
  obtain ⟨k,le,steps⟩ := path
  exact ⟨k,le,ScopedSteps.ofCount steps lookup (Nat.le_trans le cap) member⟩

theorem ScopedLe.mono {img names n m t u} (path : ScopedLe img names n t u) (bound : n≤m) :
    ScopedLe img names m t u := by
  obtain ⟨k,le,steps⟩ := path
  exact ⟨k,Nat.le_trans le bound,steps⟩

theorem ScopedLe.block {img names n a b F} (lookup : img.func a.fn=some F) (block : a.blockStep img=.next b)
    (cap : max 1 ((F.counts a.label).length-a.index)≤n) (member : a.fn∈names) : ScopedLe img names n a b :=
  ⟨_,cap,ScopedSteps.ofCount (StepsN.of_blockStep lookup block) lookup (Nat.le_refl _) member⟩

theorem ScopedLe.weaken {img small large n t u} (h : ScopedLe img small n t u)
    (include_ : ∀ name∈small, name∈large) : ScopedLe img large n t u := by
  obtain ⟨k,bound,path⟩ := h
  refine ⟨k,bound,?_⟩
  clear bound
  induction path with
  | zero => exact .zero _
  | next member step _ ih => exact .next (include_ _ member) step ih

theorem ScopedLe.trans {img names n m a b c} (p : ScopedLe img names n a b) (q : ScopedLe img names m b c) :
    ScopedLe img names (n+m) a c := by
  obtain ⟨i,hi,x⟩ := p; obtain ⟨j,hj,y⟩ := q
  exact ⟨i+j,Nat.add_le_add hi hj,x.trans y⟩

end ProvableZdr.Llama2c.Main
