import ProvableZdr.Llama2c.Launch.HeapCarry

namespace ProvableZdr.Llama2c.ChatLoop
open Spec Composition Composition.Concrete Mallocng

/-- Invert an arbitrary receipt history at a physical allocator return. A
    trailing travel cannot skip that return. Either tag for 57 bytes yields
    the same physical request and charge for the induction step. -/
theorem allHeapsAtReturn {l : Launch} {start finish request} (paid : ReturnedCall l start finish request)
    {P : HeapState → Prop}
    (step : ∀ entry I J n, (∃ fixed k, Receipts l entry I fixed k) →
      ReturnedCall l entry finish n → Budget.CallCharge n (reg (atPrefix l finish) .rax) I J → P J) :
    ∀ J fixed k, Receipts l finish J fixed k → P J := by
  intro J fixed k history
  generalize ending : finish = stop at history
  induction history with
  | start =>
    obtain ⟨turns,nonempty,eq⟩ := paid.interval
    exact (nonempty (List.append_eq_nil_iff.mp (eq.symm.trans ending)).2).elim
  | @travel ds H fixed k prior turns gap ih =>
    cases turns with
    | nil => exact ih (by simpa using ending)
    | cons d rest =>
      exact (gap start finish [] (by simpa using ending.symm) (by rw [ending]; simp) request paid).elim
  | fixed prior returned _ _ charge _ =>
    subst finish
    exact step _ _ _ _ ⟨_,_,prior⟩ returned charge
  | encode prior returned _ _ charge _ =>
    subst finish
    exact step _ _ _ _ ⟨_,_,prior⟩ returned charge
  | free prior returned _ _ charge _ =>
    subst finish
    exact step _ _ _ _ ⟨_,_,prior⟩ returned charge

/-- A scratch return advances the logical encode count for every recorded
    heap at the successor, including histories which used a fixed receipt. -/
theorem allEncodeAtReturn {l : Launch} {start finish built fixed k}
    (paid : ReturnedCall l start finish (some 57))
    (entry : ∀ ds n, ReturnedCall l ds finish n → n = some 57 ∧
      ∀ I ns count, Receipts l ds I ns count → Budget.Ordinary built I fixed k) :
    ∀ J ns count, Receipts l finish J ns count → Budget.Ordinary built J fixed (k+1) := by
  apply allHeapsAtReturn paid (P := fun J => Budget.Ordinary built J fixed (k+1))
  rintro ds I J n ⟨ns,count,prior⟩ returned charge
  obtain ⟨rfl,before⟩ := entry ds n returned
  exact (before I ns count prior).encode charge

end ProvableZdr.Llama2c.ChatLoop
