import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec
import ProvableZdr.Llama2c.Musl.Fn.MemchrSpan

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio.Formats

/-- An input string outside the entire write footprint of the dry core. -/
structure DryText (c : Call) (B p : BitVec 64) (bs : Bytes) : Prop where
  text : ProvableZdr.Llama2c.CString c.mem p bs
  apart : Apart c.mem p (bs.length + 1) B 328

theorem DryText.afterWrites {c B p bs m} (s : DryText c B p bs) (writes : KeptBytes c.mem m [(B,328)]) :
    ProvableZdr.Llama2c.CString m p bs := by
  refine ⟨s.text.1, writes.readable s.text.2.1, ?_⟩
  intro i hi
  have bound : i < bs.length + 1 := by simpa using hi
  have addr := toNat_add_ofNat s.text.2.1.1 bound
  refine (writes.load (n := 8) (by have := s.text.2.1.1; change _ + 1 ≤ _; omega) ?_).trans (s.text.2.2 i hi)
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  apply Apart.symm
  apply s.apart.symm.sub s.text.2.1.1 <;> omega

theorem DryText.tail {c B p b bs} (s : DryText c B p (b :: bs)) : DryText c B (p + 1) bs := by
  have low := s.text.2.1.1
  have addr := toNat_add_ofNat low (show 1 < (b :: bs).length + 1 by simp)
  refine ⟨s.text.tail, Apart.symm (s.apart.symm.sub low ?_ ?_)⟩ <;> simp at * <;> omega

theorem DryText.dropLiteral (lit : Bytes) {c B p tail} (s : DryText c B p (lit ++ tail)) :
    DryText c B (p + BitVec.ofNat 64 lit.length) tail := by
  induction lit generalizing p with
  | nil => simpa using s
  | cons b bs ih =>
    have h := ih s.tail
    rw [List.length_cons, BitVec.ofNat_add]
    rw [show p + (BitVec.ofNat 64 bs.length + 1#64) = p + 1 + BitVec.ofNat 64 bs.length by bv_omega]
    exact h

structure DryTable (c : Call) (B : BitVec 64) (k : ArgKind) : Prop where
  state : TableAt c.mem (stateWord k) [(B,328)]

theorem DryTable.afterWrites {c B k m} (h : DryTable c B k) (writes : KeptBytes c.mem m [(B,328)]) :
    Readable m (stateWord k).addr 1 ∧ memLoad m (stateWord k).addr 8 = BitVec.ofNat 8 k.code := by
  refine ⟨writes.readable h.state.readable, ?_⟩
  have same := writes.load (n := 8) h.state.readable.1 h.state.apart
  exact same.trans (h.state.load.trans (tableValues k).1)

end ProvableZdr.Llama2c.Musl.Fmt.Print
