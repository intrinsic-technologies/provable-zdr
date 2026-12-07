import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.Musl.Fn.SortDispatch

namespace ProvableZdr.Llama2c.TokenOrder

open X86 X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs Img

def difference (x y : UInt8) : BitVec 32 := x.toBitVec.setWidth 32 - y.toBitVec.setWidth 32

/-- Number of equal nonzero bytes and the signed C result at the first difference. -/
def comparison : List UInt8 → List UInt8 → Nat × BitVec 32
  | [], [] => (0, 0)
  | [], y :: _ => (0, difference 0 y)
  | x :: _, [] => (0, difference x 0)
  | x :: xs, y :: ys =>
    if x = y then
      let rest := comparison xs ys
      (rest.1 + 1, rest.2)
    else (0, difference x y)

theorem prefix_bound (xs ys : List UInt8) : (comparison xs ys).1 ≤ xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [comparison]
  | cons x xs ih =>
    cases ys with
    | nil => simp [comparison]
    | cons y ys =>
      simp only [comparison, List.length_cons]
      split <;> simp [ih]

theorem scan {k a b i} {xs ys : List UInt8}
    (left : CString k (a+i) xs) (right : CString k (b+i) ys) :
    Strcmp.Scan k a b i (comparison xs ys).1 (comparison xs ys).2 := by
  induction xs generalizing ys i with
  | nil =>
    obtain ⟨ra, za⟩ := left.head
    cases ys with
    | nil =>
      exact .nul ra right.head.1 za right.head.2
    | cons y ys =>
      obtain ⟨rb, yb⟩ := right.head
      change memLoad k (b+i) 8 = y.toBitVec at yb
      change memLoad k (a+i) 8 = 0 at za
      have h := Strcmp.Scan.mismatch (a := a) (b := b) (i := i) ra rb
        (by rw [za, yb]; exact Ne.symm right.head_nonzero)
      rw [za, yb] at h; exact h
  | cons x xs ih =>
    obtain ⟨ra, xa⟩ := left.head
    change memLoad k (a+i) 8 = x.toBitVec at xa
    cases ys with
    | nil =>
      obtain ⟨rb, zb⟩ := right.head
      change memLoad k (b+i) 8 = 0 at zb
      have h := Strcmp.Scan.mismatch (a := a) (b := b) (i := i) ra rb
        (by rw [xa, zb]; exact left.head_nonzero)
      rw [xa, zb] at h; exact h
    | cons y ys =>
      obtain ⟨rb, yb⟩ := right.head
      change memLoad k (b+i) 8 = y.toBitVec at yb
      by_cases eq : x = y
      · subst y
        simp only [comparison, ↓reduceIte]
        apply Strcmp.Scan.same ra rb (xa.trans yb.symm) (yb ▸ right.head_nonzero)
        apply ih
        · simpa only [BitVec.add_assoc] using left.tail
        · simpa only [BitVec.add_assoc] using right.tail
      · have h := Strcmp.Scan.mismatch (a := a) (b := b) (i := i) ra rb
          (by rw [xa, yb]; exact fun h => eq (UInt8.toBitVec_inj.mp h))
        rw [xa, yb] at h
        simpa only [comparison, ite_eq_right eq, difference] using h

theorem diff_sign (x y : UInt8) :
    ((difference x y).toInt < 0 ↔ x < y) ∧ (difference x y = 0 ↔ x = y) := by
  rw [UInt8.lt_iff_toBitVec_lt, ← UInt8.toBitVec_inj]
  unfold difference
  generalize x.toBitVec = a
  generalize y.toBitVec = b
  have small (v : BitVec 8) : (v.setWidth 32).toInt = v.toNat := by
    rw [BitVec.toInt_eq_toNat_of_lt (by bv_omega)]
    bv_omega
  have diff : (a.setWidth 32 - b.setWidth 32).toInt = (a.toNat : Int) - b.toNat := by
    rw [BitVec.toInt_sub, small, small, Int.bmod_eq_of_le] <;> have := a.isLt <;> have := b.isLt <;> omega
  rw [diff]
  constructor <;> constructor <;> intro h <;> bv_omega

/-- Lexicographic order of raw unsigned bytes, as used for tokenizer keys. -/
theorem sign {xs ys : List UInt8} (xn : 0 ∉ xs) (yn : 0 ∉ ys) :
    ((comparison xs ys).2.toInt < 0 ↔ List.Lex (· < ·) xs ys) ∧
    ((comparison xs ys).2 = 0 ↔ xs = ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => decide +kernel
    | cons y ys =>
      have ne : (0 : UInt8) ≠ y := fun eq => yn (eq ▸ List.mem_cons_self)
      have lt : 0 < y := by
        rw [UInt8.lt_iff_toBitVec_lt]
        have hn : y.toBitVec ≠ 0 := fun e => ne (UInt8.toBitVec_inj.mp e).symm
        generalize y.toBitVec = b at *
        change (0 : BitVec 8) < b
        bv_omega
      exact ⟨⟨fun _ => .nil, fun _ => (diff_sign 0 y).1.mpr lt⟩,
        ⟨fun h => False.elim (ne ((diff_sign 0 y).2.mp h)), fun h => by cases h⟩⟩
  | cons x xs ih =>
    cases ys with
    | nil =>
      have ne : x ≠ 0 := fun eq => xn (eq ▸ List.mem_cons_self)
      refine ⟨⟨fun h => ?_, fun h => by cases h⟩, ⟨fun h => False.elim (ne ((diff_sign x 0).2.mp h)), fun h => by cases h⟩⟩
      have lt := (diff_sign x 0).1.mp h
      change x.toBitVec.toNat < 0 at lt
      omega
    | cons y ys =>
      by_cases h : x = y
      · subst y
        obtain ⟨sl, eq⟩ := ih (fun m => xn (List.mem_cons_of_mem _ m)) (fun m => yn (List.mem_cons_of_mem _ m))
        simp only [comparison, ↓reduceIte, List.cons.injEq, true_and]
        refine ⟨sl.trans ⟨List.Lex.cons, ?_⟩, eq⟩
        intro lex
        cases lex with
        | cons h => exact h
        | rel lt => change x.toNat < x.toNat at lt; omega
      · simp only [comparison, ite_eq_right h]
        refine ⟨(diff_sign x y).1.trans ⟨List.Lex.rel, ?_⟩, ?_⟩
        · intro lex
          cases lex with
          | rel lt => exact lt
          | cons => contradiction
        · simp only [(diff_sign x y).2, h, List.cons.injEq, false_and]

/-- The release comparator's input is two readable TokenIndex pointers, each
containing a pointer to a byte string. The id and padding do not affect order. -/
structure Context extends Call where
  left : List UInt8
  right : List UInt8

def spec : FnSpec KernelData where
  Ctx := Context
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Readable m (word v 7) 8 ∧ Readable m (word v 6) 8 ∧
    CString m (memLoad m (word v 7) 64) c.left ∧ CString m (memLoad m (word v 6) 64) c.right
  post c o := c.Returns o ∧ o.store = c.mem ∧
    (((word o.values 0).setWidth 32).toInt < 0 ↔ List.Lex (· < ·) c.left c.right) ∧
    ((word o.values 0).setWidth 32 = 0 ↔ c.left = c.right)

theorem comparator_within : SatisfiesWithin image "compare_tokens" spec
    (fun c => 7 * (comparison c.left c.right).1 + 18) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, ra, rb, sa, sb⟩
  let d : Strcmp.Context := ⟨c.toCall, (comparison c.left c.right).1, (comparison c.left c.right).2⟩
  have pre : CompareTokens.spec.pre d c.args c.mem := by
    refine ⟨⟨rfl, rfl⟩, ret, ra, rb, ?_⟩
    apply scan
    · simpa using sa
    · simpa using sb
  obtain ⟨t, o, ent, run, post, mem, val⟩ := CompareTokens.within d c.args c.mem pre
  refine ⟨t, o, ent, run, post, mem, ?_⟩
  rw [val]
  simpa [d] using sign sa.1 sb.1

end ProvableZdr.Llama2c.TokenOrder
