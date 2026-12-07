import P256.Proofs.PublicPoint.Order.Addition

namespace P256.Proofs.PublicPoint.Order

open Standards.SECG.ECC
open P256.Spec.Operations (domain)
open P256.Proofs.Projective.Multiply.Group

abbrev Carrier := { q : Curve.Point // Curve.onCurve domain q = true }

def plus (a b : Carrier) : Carrier :=
  ⟨Curve.add domain a.val b.val, p256_add_closed _ _ a.property b.property⟩

theorem plus_assoc (a b c : Carrier) : plus (plus a b) c = plus a (plus b c) :=
  Subtype.ext (p256_add_laws.assoc _ _ _ a.property b.property c.property)

theorem plus_comm (a b : Carrier) : plus a b = plus b a :=
  Subtype.ext (p256_add_comm _ _ a.property b.property)

def zero : Carrier := ⟨.infinity, rfl⟩

theorem plus_zero (a : Carrier) : plus a zero = a := by
  obtain ⟨a, ha⟩ := a
  cases a <;> rfl

def total (l : List Carrier) := l.foldr plus zero

theorem total_perm {l r : List Carrier} (h : l.Perm r) : total l = total r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (plus a) ih
  | swap a b l =>
    change plus b (plus a (total l)) = plus a (plus b (total l))
    rw [← plus_assoc, plus_comm b a, plus_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def times (q : Carrier) : Nat → Carrier
  | 0 => zero
  | k+1 => plus (times q k) q

theorem times_val (q : Carrier) (k : Nat) :
    (times q k).val = multiple domain q.val k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => Curve.add domain a q.val) ih

theorem total_translate (q : Carrier) (l : List Carrier) :
    total (l.map (plus q)) = plus (times q l.length) (total l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change plus (plus q a) (total (l.map (plus q))) =
      plus (plus (times q l.length) q) (plus a (total l))
    rw [ih, plus_assoc, ← plus_assoc a, plus_comm a (times q l.length),
      plus_assoc, ← plus_assoc q, plus_comm q (times q l.length)]

end P256.Proofs.PublicPoint.Order
