import P256.Proofs.PublicPoint.Order.Counting
import Init.Data.List.FinRange

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open P256.Proofs.Projective
open Algebra Lean.Grind Fin.NatCast Fin.IntCast

private abbrev root (x y : Fp) :=
  Affine.onCurve (domain.a : Fp) (domain.b : Fp) (.affine x y)

private def point (x y : Fp) (h : root x y) : Carrier :=
  ⟨decodePoint (.affine x y), decode_onCurve _ h⟩

private noncomputable def fiber (x : Fp) : List Carrier := by
  classical
  exact if h : ∃ y, root x y then
    let y := h.choose
    [point x y h.choose_spec, point x (-y) (Affine.neg_onCurve _ _ _ h.choose_spec)]
  else []

private theorem eq_negative {F : Type} [Field F] {a b : F} (h : a+b=0) : a = -b := by grind

private theorem mem_fiber (x y : Fp) (hy : root x y) : point x y hy ∈ fiber x := by
  classical
  have h : ∃ z, root x z := ⟨y, hy⟩
  rw [fiber, dite_eq_left h]
  have he : y*y = h.choose*h.choose := hy.trans h.choose_spec.symm
  rcases Affine.square_eq_square_cases y h.choose he with he | he
  · simp [he]
  · have he' : y = -h.choose := eq_negative he
    simp [he']

private theorem fiber_bound (x : Fp) : (fiber x).length ≤ 2 := by
  classical
  unfold fiber
  split <;> simp

open Classical in
private noncomputable def uniquePoints : List Carrier → List Carrier
  | [] => []
  | a :: l => if a ∈ l then uniquePoints l else a :: uniquePoints l

private theorem mem_unique (a : Carrier) (l : List Carrier) :
    a ∈ uniquePoints l ↔ a ∈ l := by
  induction l with
  | nil => simp [uniquePoints]
  | cons b l ih =>
    simp only [uniquePoints]
    split
    · rename_i hb
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hb) id⟩
    · simp only [List.mem_cons, ih]

private theorem unique_nodup (l : List Carrier) : (uniquePoints l).Nodup := by
  induction l with
  | nil => simp [uniquePoints]
  | cons b l ih =>
    simp only [uniquePoints]
    split <;> simp_all [List.nodup_cons, mem_unique]

private theorem unique_bound (l : List Carrier) : (uniquePoints l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons b l ih =>
    simp only [uniquePoints]
    split <;> simp_all <;> omega

noncomputable def points : List Carrier :=
  uniquePoints (zero :: (List.finRange domain.p).flatMap fiber)

theorem points_nodup : points.Nodup := by
  unfold points
  exact unique_nodup _

theorem mem_points (q : Carrier) : q ∈ points := by
  unfold points
  rw [mem_unique]
  obtain ⟨p, hp⟩ := q
  cases p with
  | infinity => exact List.mem_cons_self
  | affine x y =>
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    have hy : root (x : Fp) (y : Fp) := encode_onCurve _ hp
    refine ⟨(x : Fp), List.mem_finRange _, ?_⟩
    have he : point (x : Fp) (y : Fp) hy = ⟨.affine x y, hp⟩ :=
      Subtype.ext (decode_encode _ hp)
    exact he ▸ mem_fiber (x : Fp) (y : Fp) hy

private theorem enumeration_bound {n : Nat} (f : Fin n → List Carrier)
    (hf : ∀ x, (f x).length ≤ 2) :
    (uniquePoints (zero :: (List.finRange n).flatMap f)).length ≤ 2*n + 1 := by
  have hb (l : List (Fin n)) : (l.flatMap f).length ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have := hf x
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have hu := unique_bound (zero :: (List.finRange n).flatMap f)
  have hl := hb (List.finRange n)
  rw [List.length_finRange] at hl
  exact Nat.le_trans hu (Nat.add_le_add_right hl 1)

theorem points_bound : points.length ≤ 2 * domain.p + 1 :=
  enumeration_bound fiber fiber_bound

attribute [irreducible] points

end P256.Proofs.PublicPoint.Order
