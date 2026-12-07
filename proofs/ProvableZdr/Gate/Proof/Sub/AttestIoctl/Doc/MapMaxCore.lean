import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderHead

/-! # Small facts for the `map_max` contract

Mirrors `BstrMaxCore.lean` in this namespace: `mapMax_cborHead_bounds` (the value of a CBOR head
is below `2^64`, its end at most the size),
`mapMax_attest_of_word` / `mapMax_word_of_attest` (`wordAt` and the byte form `AttestEnc.AttestWord`),
`mapMax_bytesAt_of_same` / `mapMax_wordAt_of_same` (reads through equal bytes), plus `mapMax_bytesAt_of_ext`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser CallSetup X86Proofs

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead

/-! ### `cborHead` -/

/-- The Spec's `cborHead` (private in `ProvableZdr/Spec/Gate/Wire.lean`), restated. -/
def mapMax_cborHeadB (b : ByteArray) (pos major : Nat) : Option (Nat × Nat) := do
  let h := (← b.data[pos]?).toNat
  guard (h / 32 == major)
  let ai := h % 32
  if ai < 24 then return (ai, pos + 1)
  guard (ai ≤ 27)
  let next := pos + 1 + 2 ^ (ai - 24)
  guard (next ≤ b.size)
  return (Hpke.fromBE (b.extract (pos + 1) next), next)

theorem mapMax_cborHead_eq : CborHead = mapMax_cborHeadB := by
  funext b pos major
  rfl

private theorem mapMax_foldl_octets_lt (l : List UInt8) (acc : Nat) :
    l.foldl (fun value byte => 256 * value + byte.toNat) acc < (acc + 1) * 256 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have step := ih (256 * acc + x.toNat)
    have hx : x.toNat < 256 := x.toNat_lt
    have mono : (256 * acc + x.toNat + 1) * 256 ^ l.length ≤ (acc + 1) * 256 ^ (l.length + 1) := by
      rw [Nat.pow_succ]
      have : 256 * acc + x.toNat + 1 ≤ (acc + 1) * 256 := by omega
      calc (256 * acc + x.toNat + 1) * 256 ^ l.length ≤ ((acc + 1) * 256) * 256 ^ l.length :=
            Nat.mul_le_mul_right _ this
        _ = (acc + 1) * (256 ^ l.length * 256) := by rw [Nat.mul_assoc, Nat.mul_comm 256]
    omega

theorem mapMax_fromBE_lt (input : ByteArray) : Hpke.fromBE input < 256 ^ input.size := by
  have h := mapMax_foldl_octets_lt input.data.toList 0
  simp only [Nat.zero_add, Nat.one_mul, Array.length_toList] at h
  change input.data.foldl (fun value byte => 256 * value + byte.toNat) 0 < 256 ^ input.data.size
  rw [← Array.foldl_toList]
  exact h

/-- The bounds of a CBOR head: it starts inside the bytes, ends at most at their end, and its
value fits in 64 bits. -/
theorem mapMax_cborHead_bounds {b : ByteArray} {pos major v p : Nat}
    (head : CborHead b pos major = some (v, p)) : pos < b.size ∧ p ≤ b.size ∧ v < 2 ^ 64 := by
  rw [mapMax_cborHead_eq] at head
  unfold mapMax_cborHeadB at head
  cases hb : b.data[pos]? with
  | none => simp [hb] at head
  | some byte =>
    have inside : pos < b.size := by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      exact this
    simp only [hb, bind, Option.bind] at head
    by_cases major_ok : (byte.toNat / 32 == major) = true
    · simp only [major_ok, guard, ↓reduceIte, pure] at head
      by_cases small : byte.toNat % 32 < 24
      · simp only [small, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at head
        obtain ⟨rfl, rfl⟩ := head
        exact ⟨inside, inside, by omega⟩
      · simp only [small, ↓reduceIte] at head
        by_cases le27 : byte.toNat % 32 ≤ 27
        · simp only [le27, ↓reduceIte] at head
          by_cases fits : pos + 1 + 2 ^ (byte.toNat % 32 - 24) ≤ b.size
          · simp only [fits, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at head
            obtain ⟨rfl, rfl⟩ := head
            refine ⟨inside, fits, ?_⟩
            have width : 2 ^ (byte.toNat % 32 - 24) ≤ 8 := by
              have : byte.toNat % 32 - 24 ≤ 3 := by omega
              calc 2 ^ (byte.toNat % 32 - 24) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) this
                _ = 8 := rfl
            have size : (b.extract (pos + 1) (pos + 1 + 2 ^ (byte.toNat % 32 - 24))).size ≤ 8 := by
              simp only [ByteArray.size_extract]
              omega
            have lt := mapMax_fromBE_lt (b.extract (pos + 1) (pos + 1 + 2 ^ (byte.toNat % 32 - 24)))
            calc _ < 256 ^ (b.extract (pos + 1) (pos + 1 + 2 ^ (byte.toNat % 32 - 24))).size := lt
              _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) size
              _ = 2 ^ 64 := rfl
          · simp [fits] at head
        · simp [le27] at head
    · simp [major_ok, guard] at head

/-! ### Words -/

/-- Copy of `Receive.byteArray_toList_eq_data_toList` (private, `LoadSym`). -/
private theorem mapMax_byteArray_toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  have go : ∀ k i r, i + k = b.size → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hik
      have hge : ¬ (i < b.size) := by omega
      unfold ByteArray.toList.loop
      simp only [hge, ↓reduceIte]
      have hdrop : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by rw [Array.length_toList]; exact Nat.le_of_not_lt hge)
      simp [hdrop]
    | succ k ih =>
      intro i r hik
      have hlt : i < b.size := by omega
      unfold ByteArray.toList.loop
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (b.get! i :: r) (by omega)]
      have hget : b.get! i = b.data.toList[i]'(by rw [Array.length_toList]; exact hlt) := by
        change b.data.getD i 0 = _
        simp [Array.getD, hlt, Array.getElem_toList]
      rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget, ← List.drop_eq_getElem_cons]
  have h := go b.size 0 [] (by omega)
  simpa [ByteArray.toList] using h

/-- Copy of `Receive.littleBytes8_list` (private, `LoadSym`). -/
private theorem mapMax_littleBytes8_list (n : Nat) :
    (littleBytes 8 n).data.toList =
      [UInt8.ofNat (n / 256 ^ 0 % 256), UInt8.ofNat (n / 256 ^ 1 % 256),
       UInt8.ofNat (n / 256 ^ 2 % 256), UInt8.ofNat (n / 256 ^ 3 % 256),
       UInt8.ofNat (n / 256 ^ 4 % 256), UInt8.ofNat (n / 256 ^ 5 % 256),
       UInt8.ofNat (n / 256 ^ 6 % 256), UInt8.ofNat (n / 256 ^ 7 % 256)] := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [littleBytes, octets, Hpke.be, Standards.SECG.ECC.Encoding.natToOctets,
    mapMax_byteArray_toList_eq_data_toList, Array.toList_map, hr]

private theorem mapMax_littleBytes8_size (n : Nat) : (littleBytes 8 n).size = 8 := by
  rw [show (littleBytes 8 n).size = (littleBytes 8 n).data.toList.length from Array.length_toList.symm,
    mapMax_littleBytes8_list n]
  rfl

/-- Copy of `Receive.littleBytes8_get` (private, `LoadSym`). -/
private theorem mapMax_littleBytes8_get (n : Nat) (k : Nat) (hk : k < 8) (hlt : n < 2 ^ 64) :
    (littleBytes 8 n).data[k]'(by rw [show (littleBytes 8 n).data.size = (littleBytes 8 n).size from rfl, mapMax_littleBytes8_size]; exact hk) =
      storedByte (BitVec.ofNat 64 n) k := by
  have hlt' : k < (littleBytes 8 n).data.toList.length := by rw [mapMax_littleBytes8_list]; exact hk
  rw [← Array.getElem_toList hlt']
  have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [mapMax_littleBytes8_list n, List.getElem_cons_zero, List.getElem_cons_succ, storedByte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofNat _).toNat
    simp

theorem mapMax_attest_of_word {s : KernelState} {a n : Nat} (lt : n < 2 ^ 64) (w : wordAt s a n) :
    AttestEnc.AttestWord s a (BitVec.ofNat 64 n) := by
  intro j hj
  have g := Receive.gateByte_of_bytesAt w j (by rw [mapMax_littleBytes8_size]; exact hj)
  rw [mapMax_littleBytes8_get n j hj lt] at g
  exact g

theorem mapMax_word_of_attest {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {a n : Nat} (lt : n < 2 ^ 64) (w : AttestEnc.AttestWord s a (BitVec.ofNat 64 n)) :
    wordAt s a n :=
  Receive.wordAt_of_gateBytes m sel lt (fun k => w k.val k.isLt)

/-- Bytes read through equal bytes. -/
theorem mapMax_bytesAt_of_same {h u} (m : Control.MachineControl h u) (sel : Control.selected u)
    {s : KernelState} {a : Nat} {v : ByteArray}
    (same : ∀ j < v.size, Control.gateByte u (a + j) = Control.gateByte s (a + j))
    (w : bytesAt s a v) : bytesAt u a v :=
  Receive.bytesAt_of_gateBytes m sel fun i =>
    (same i.val i.isLt).trans (Receive.gateByte_of_bytesAt w i.val i.isLt)

/-- A word read through equal bytes. -/
theorem mapMax_wordAt_of_same {h u} (m : Control.MachineControl h u) (sel : Control.selected u)
    {s : KernelState} {a n : Nat}
    (same : ∀ j < 8, Control.gateByte u (a + j) = Control.gateByte s (a + j))
    (w : wordAt s a n) : wordAt u a n :=
  mapMax_bytesAt_of_same m sel (fun j hj => same j (by rw [mapMax_littleBytes8_size] at hj; exact hj)) w

/-- Bytes read in a state with the same kernel data. -/
theorem mapMax_bytesAt_of_ext {s u : KernelState} (e : u.external = s.external) {a : Nat} {v : ByteArray}
    (w : bytesAt s a v) : bytesAt u a v := by
  unfold bytesAt memory at *
  rw [e]
  exact w

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
