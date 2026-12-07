import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Segments
import ProvableZdr.Gate.Proof.Crypto.Word
import ProvableZdr.Gate.Contracts.Receive.LoadSym

/-! # Bytes and words at one state

Facts at one state are unique (`bytesAt_unique`, `wordAt_eq`); byte facts move along gate-byte
agreement to a state with machine control (`bytesAt_move`, `DecAt.move`); a key read inside the
reply is a slice of it (`extract_of_bytesAt`, `bytesAt_extract`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser

theorem bytesAt_unique {s : KernelState} {a : Nat} {x y : ByteArray} (hx : bytesAt s a x)
    (hy : bytesAt s a y) (size : x.size = y.size) : x = y := by
  unfold bytesAt at hx hy
  rw [size, hy] at hx
  exact (Option.some.inj hx).symm

/-- Copy of `Receive.byteArray_toList_eq_data_toList` (private, `LoadSym`). -/
private theorem words_toList (b : ByteArray) : b.toList = b.data.toList := by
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
private theorem words_list (n : Nat) :
    (littleBytes 8 n).data.toList =
      [UInt8.ofNat (n / 256 ^ 0 % 256), UInt8.ofNat (n / 256 ^ 1 % 256),
       UInt8.ofNat (n / 256 ^ 2 % 256), UInt8.ofNat (n / 256 ^ 3 % 256),
       UInt8.ofNat (n / 256 ^ 4 % 256), UInt8.ofNat (n / 256 ^ 5 % 256),
       UInt8.ofNat (n / 256 ^ 6 % 256), UInt8.ofNat (n / 256 ^ 7 % 256)] := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [littleBytes, octets, Hpke.be, Standards.SECG.ECC.Encoding.natToOctets,
    words_toList, Array.toList_map, hr]

theorem littleBytes8_inj {a b : Nat} (eq : littleBytes 8 a = littleBytes 8 b) :
    a % 2 ^ 64 = b % 2 ^ 64 := by
  have l := congrArg (fun x : ByteArray => x.data.toList) eq
  simp only [words_list, List.cons.injEq, and_true] at l
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := l
  have n0 := congrArg UInt8.toNat b0
  have n1 := congrArg UInt8.toNat b1
  have n2 := congrArg UInt8.toNat b2
  have n3 := congrArg UInt8.toNat b3
  have n4 := congrArg UInt8.toNat b4
  have n5 := congrArg UInt8.toNat b5
  have n6 := congrArg UInt8.toNat b6
  have n7 := congrArg UInt8.toNat b7
  simp only [UInt8.toNat_ofNat', Nat.reducePow, Nat.div_one] at n0 n1 n2 n3 n4 n5 n6 n7
  omega

/-- Two words at one address agree modulo `2^64`. -/
theorem wordAt_mod {s : KernelState} {a m n : Nat} (hm : wordAt s a m) (hn : wordAt s a n) :
    m % 2 ^ 64 = n % 2 ^ 64 :=
  littleBytes8_inj (bytesAt_unique hm hn (by rw [Crypto.littleBytes_size, Crypto.littleBytes_size]))

theorem wordAt_eq {s : KernelState} {a m n : Nat} (hm : wordAt s a m) (hn : wordAt s a n)
    (lm : m < 2 ^ 64) (ln : n < 2 ^ 64) : m = n := by
  have := wordAt_mod hm hn
  rwa [Nat.mod_eq_of_lt lm, Nat.mod_eq_of_lt ln] at this

/-- Bytes move to a state with the same gate bytes there. -/
theorem bytesAt_move {h : List Edge} {u s : KernelState} {addr : Nat} {bs : ByteArray}
    (m : Control.MachineControl h s) (sel : Control.selected s) (hb : bytesAt u addr bs)
    (agree : ∀ i < bs.size, Control.gateByte s (addr + i) = Control.gateByte u (addr + i)) :
    bytesAt s addr bs :=
  Receive.bytesAt_of_gateBytes m sel fun i => by
    rw [agree i.val i.isLt]
    exact Receive.gateByte_of_bytesAt hb i.val i.isLt

theorem wordAt_move {h : List Edge} {u s : KernelState} {addr n : Nat}
    (m : Control.MachineControl h s) (sel : Control.selected s) (hw : wordAt u addr n)
    (agree : ∀ i < 8, Control.gateByte s (addr + i) = Control.gateByte u (addr + i)) :
    wordAt s addr n :=
  bytesAt_move m sel hw fun i lt => agree i (by rw [Crypto.littleBytes_size] at lt; exact lt)

/-- `Dec` at `0x447a50` over the reply at `0x44e040` moves along `DecodeBytes` agreement. -/
theorem DecAt.move {h : List Edge} {u s : KernelState} {raw : ByteArray} {pos : Nat}
    (m : Control.MachineControl h s) (sel : Control.selected s)
    (dec : DecAt u 0x447a50 0x44e040 raw pos) (size : raw.size ≤ 0x3000)
    (agree : ∀ a, DecodeBytes a → Control.gateByte s a = Control.gateByte u a) :
    DecAt s 0x447a50 0x44e040 raw pos := by
  obtain ⟨wb, wl, wp, st, bs⟩ := dec
  refine ⟨wordAt_move m sel wb fun i lt => agree _ (Or.inl (by omega)),
    wordAt_move m sel wl fun i lt => agree _ (Or.inl (by omega)),
    wordAt_move m sel wp fun i lt => agree _ (Or.inl (by omega)),
    by rw [agree _ (Or.inl (by omega))]; exact st,
    bytesAt_move m sel bs fun i lt => agree _ (Or.inr (Or.inr (by omega)))⟩

/-- A key read at `b + q` inside `raw` at `b` is a slice of `raw`. -/
theorem extract_of_bytesAt {u : KernelState} {b q : Nat} {raw key : ByteArray}
    (hr : bytesAt u b raw) (hk : bytesAt u (b + q) key) (fit : q + key.size ≤ raw.size) :
    raw.extract q (q + key.size) = key := by
  apply ByteArray.ext_getElem
  · simp only [ByteArray.size_extract]
    omega
  · intro i hi hi'
    rw [ByteArray.getElem_extract]
    have r := Receive.gateByte_of_bytesAt hr (q + i) (ByteArray.getElem_extract_aux hi)
    have k := Receive.gateByte_of_bytesAt hk i hi'
    rw [show b + q + i = b + (q + i) by omega, r] at k
    simpa [ByteArray.getElem_eq_getElem_data] using k

/-- The tail of `raw` from `q` is at `b + q`. -/
theorem bytesAt_extract {h : List Edge} {s : KernelState} {b q : Nat} {raw : ByteArray}
    (m : Control.MachineControl h s) (sel : Control.selected s) (hr : bytesAt s b raw) :
    bytesAt s (b + q) (raw.extract q raw.size) :=
  Receive.bytesAt_of_gateBytes m sel fun i => by
    have lt : q + i.val < raw.size := ByteArray.getElem_extract_aux i.isLt
    rw [show b + q + i.val = b + (q + i.val) by omega, Receive.gateByte_of_bytesAt hr _ lt]
    simp

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
