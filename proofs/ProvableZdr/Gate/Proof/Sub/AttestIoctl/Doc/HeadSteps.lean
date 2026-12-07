import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderHead
import ProvableZdr.Gate.Contracts.Receive.LoadSym

/-! # Tools for the walk through `Dec::head`

* `walk_frames`: a predicate `S above t` on the states of a frame interval, indexed by the frames
  pushed above the body's own, holds at the end of the interval if it holds at the start and every
  edge moves it along the edge's stack change: a kept stack keeps the index, a push adds the pushed
  frame, a pop removes the top one. A pop at index `[]` never happens inside a frame interval, so it
  needs no case. Each edge also gets the invariant after it.
* Bytes and words in the gate BSS: loads (`load8`, `load_word`, `loaded_byte`), stores
  (`stored_word`, `stored_byte`), the bytes of one write (`writeBytes_in`), and `wordAt` as
  `AttestWord` (`attest_of_word`, `word_of_attest`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup X86 X86Proofs X86.UserProcess
open AttestEnc (AttestWord)

/-! ### The walk -/

/-! ### Arithmetic -/

theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofNat_add_ofNat (x k : Nat) :
    BitVec.ofNat 64 x + BitVec.ofNat 64 k = BitVec.ofNat 64 (x + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]

/-! ### Bytes and words in the BSS -/

/-- Copy of `Receive.memLoad_of_gateBytes` (private, `WeightsControl`). -/
theorem memLoad_of_bytes {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {n : Nat} {word : BitVec n}
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + n / 8 ≤ 0x554728) (div8 : n % 8 = 0)
    (bytes : ∀ i < n / 8, Control.gateByte s (a.toNat + i) = some (storedByte word i)) :
    memLoad s.external a n = word := by
  apply memLoad_eq_of_memByte div8
  intro i hi'
  have actual := Receive.weights_bss_word_byte m active a (memLoad s.external a n) rfl i hi' (by omega) (by omega)
  have eq := Option.some.inj (actual.symm.trans (bytes i hi'))
  rw [← storedByte_memLoad s.external a i hi', eq]

/-- A loaded byte. -/
theorem load8 {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {v : UInt8} (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 1 ≤ 0x554728)
    (byte : Control.gateByte s a.toNat = some v) :
    memLoad s.external a 8 = BitVec.ofNat 8 v.toNat := by
  apply memLoad_of_bytes m active lo hi rfl
  intro i hi'
  have : i = 0 := by omega
  subst this
  rw [Nat.add_zero, byte]
  congr 1
  apply UInt8.toNat.inj
  simp [storedByte]

/-- A loaded word. -/
theorem load_word {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {v : BitVec 64} (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x554728)
    (w : AttestWord s a.toNat v) : memLoad s.external a 64 = v :=
  AttestEnc.AttestWord.memLoad_eq m active w lo hi

/-- A stored word. -/
theorem stored_word {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a v : BitVec 64} (w : memLoad s.external a 64 = v)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x554728) : AttestWord s a.toNat v :=
  AttestEnc.AttestWord.of_memLoad m active w lo hi

/-- A stored byte. -/
theorem stored_byte {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {a : BitVec 64} {v : BitVec 8} (w : memLoad s.external a 8 = v)
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + 1 ≤ 0x554728) :
    Control.gateByte s a.toNat = some (UInt8.ofNat v.toNat) := by
  have := Receive.weights_bss_word_byte m active a v w 0 (by decide) (by omega) (by omega)
  simpa [storedByte] using this

/-! ### `wordAt` as `AttestWord` -/

/-- Copy of `Receive.byteArray_toList_eq_data_toList` (private, `LoadSym`). -/
private theorem byteArray_toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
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
private theorem littleBytes8_list (n : Nat) :
    (littleBytes 8 n).data.toList =
      [UInt8.ofNat (n / 256 ^ 0 % 256), UInt8.ofNat (n / 256 ^ 1 % 256),
       UInt8.ofNat (n / 256 ^ 2 % 256), UInt8.ofNat (n / 256 ^ 3 % 256),
       UInt8.ofNat (n / 256 ^ 4 % 256), UInt8.ofNat (n / 256 ^ 5 % 256),
       UInt8.ofNat (n / 256 ^ 6 % 256), UInt8.ofNat (n / 256 ^ 7 % 256)] := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  simp [littleBytes, octets, Hpke.be, Standards.SECG.ECC.Encoding.natToOctets,
    byteArray_toList_eq_data_toList, Array.toList_map, hr]

theorem littleBytes8_size (n : Nat) : (littleBytes 8 n).size = 8 := by
  rw [show (littleBytes 8 n).size = (littleBytes 8 n).data.toList.length from Array.length_toList.symm,
    littleBytes8_list n]
  rfl

/-- Copy of `Receive.littleBytes8_get` (private, `LoadSym`). -/
private theorem littleBytes8_get (n : Nat) (k : Nat) (hk : k < 8) (hlt : n < 2 ^ 64) :
    (littleBytes 8 n).data[k]'(by rw [show (littleBytes 8 n).data.size = (littleBytes 8 n).size from rfl, littleBytes8_size]; exact hk) =
      storedByte (BitVec.ofNat 64 n) k := by
  have hlt' : k < (littleBytes 8 n).data.toList.length := by rw [littleBytes8_list]; exact hk
  rw [← Array.getElem_toList hlt']
  have h8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [littleBytes8_list n, List.getElem_cons_zero, List.getElem_cons_succ, storedByte,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofNat _).toNat
    simp

theorem attest_of_word {s : KernelState} {a n : Nat} (lt : n < 2 ^ 64) (w : wordAt s a n) :
    AttestWord s a (BitVec.ofNat 64 n) := by
  intro j hj
  have g := Receive.gateByte_of_bytesAt w j (by rw [littleBytes8_size]; exact hj)
  rw [littleBytes8_get n j hj lt] at g
  exact g

theorem word_of_attest {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {a n : Nat} (lt : n < 2 ^ 64) (w : AttestWord s a (BitVec.ofNat 64 n)) :
    wordAt s a n :=
  Receive.wordAt_of_gateBytes m sel lt (fun k => w k.val k.isLt)

/-- Bytes read through equal bytes. -/
theorem bytesAt_same {h u} (m : Control.MachineControl h u) (sel : Control.selected u)
    {s : KernelState} {a : Nat} {v : ByteArray}
    (same : ∀ j < v.size, Control.gateByte u (a + j) = Control.gateByte s (a + j))
    (w : bytesAt s a v) : bytesAt u a v :=
  Receive.bytesAt_of_gateBytes m sel fun i =>
    (same i.val i.isLt).trans (Receive.gateByte_of_bytesAt w i.val i.isLt)

/-- A word read through equal bytes. -/
theorem wordAt_same {h u} (m : Control.MachineControl h u) (sel : Control.selected u)
    {s : KernelState} {a n : Nat}
    (same : ∀ j < 8, Control.gateByte u (a + j) = Control.gateByte s (a + j))
    (w : wordAt s a n) : wordAt u a n :=
  bytesAt_same m sel (fun j hj => same j (by rw [littleBytes8_size] at hj; exact hj)) w

theorem AttestWord.same {s u : KernelState} {a : Nat} {v : BitVec 64}
    (same : ∀ j < 8, Control.gateByte u (a + j) = Control.gateByte s (a + j))
    (w : AttestWord s a v) : AttestWord u a v :=
  fun j hj => (same j hj).trans (w j hj)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Head
