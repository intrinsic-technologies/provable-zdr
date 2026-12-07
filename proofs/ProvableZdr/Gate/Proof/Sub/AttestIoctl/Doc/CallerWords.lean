import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerSlice

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup

/-- The complete eight-byte fields read by the caller on its successful path. -/
def WordSlot (a : Nat) : Prop :=
  a = 0x447a58 ∨ a = 0x447a60 ∨ a = 0x447b10 ∨ a = 0x447b18

private theorem slot_bounds {a} (slot : WordSlot a) :
    0x408000 ≤ a ∧ a + 8 ≤ 0x554728 ∧ ∀ j < 8, DecodeBytes (a + j) := by
  rcases slot with rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩ <;>
    intro j lt <;> unfold DecodeBytes <;> omega

theorem Snapshot.wordLoad {h u t a n} (snap : Snapshot u t)
    (machine : Control.MachineControl h t) (active : Control.selected t)
    (slot : WordSlot a) (w : wordAt u a n) :
    memLoad t.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n := by
  obtain ⟨lo, hi, within⟩ := slot_bounds slot
  exact SegC.load_of_word machine active lo hi w (fun j lt => snap.bytes _ (within j lt))

theorem Snapshot.wordOut {h u t a n} (snap : Snapshot u t)
    (machine : Control.MachineControl h t) (active : Control.selected t)
    (slot : WordSlot a) (w : memLoad t.external (BitVec.ofNat 64 a) 64 = BitVec.ofNat 64 n) :
    wordAt u a n := by
  obtain ⟨lo, hi, within⟩ := slot_bounds slot
  exact SegC.word_of_load machine active lo hi w (fun j lt => (snap.bytes _ (within j lt)).symm)

/-- A bounded eight-byte load in the response gives the corresponding byte in
the decoder's return state. -/
theorem Snapshot.readByte {h u t a} (snap : Snapshot u t)
    (machine : Control.MachineControl h t) (active : Control.selected t)
    {word : BitVec 64} (load : memLoad t.external (BitVec.ofNat 64 a) 64 = word)
    (lo : 0x44e040 ≤ a) (hi : a + 8 ≤ 0x451040) (j : Nat) (lt : j < 8) :
    Control.gateByte u (a + j) = some (storedByte word j) := by
  have addr : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have read := Receive.weights_bss_word_byte machine active _ word load j lt
    (by rw [addr]; omega) (by rw [addr]; omega)
  rw [addr] at read
  exact (snap.bytes _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).symm.trans read

/-- A nonempty key in the response inherits the address space witnessed by the
slice pointer returned on the stack. -/
theorem keyBytes {u : KernelState} {ptr : Nat} {key : ByteArray} (field : wordAt u 0x447b10 ptr)
    (bytes : ∀ i : Fin key.size, Control.gateByte u (ptr + i.val) = some key.data[i.val]) :
    bytesAt u ptr key := by
  unfold wordAt bytesAt memory at field
  cases ht : u.external.task? pid1 with
  | none => simp [ht] at field
  | some task =>
    cases hs : u.external.space? task.space with
    | none => simp [ht, hs] at field
    | some space =>
      apply Receive.bytesAt_of_observed_bytes ht hs
      intro i
      simpa using bytes ⟨i.val, by simpa using i.isLt⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Caller
