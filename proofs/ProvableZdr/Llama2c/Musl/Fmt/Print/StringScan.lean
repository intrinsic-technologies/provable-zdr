import ProvableZdr.Llama2c.Musl.Fmt.Print.Spec
import ProvableZdr.Llama2c.Musl.Fmt.Scan.File
import ProvableZdr.Llama2c.Musl.Fn.Strnlen
import ProvableZdr.Llama2c.Musl.Fmt.Readable

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio.Formats

/-- Readability of the aligned word containing a readable byte. -/
def AlignedRead : Prop := ∀ (m : KernelData) (a : BitVec 64), Readable m a 1 →
  Readable m (a &&& ~~~(7#64)) 8

/-- B2's per-page readability lemma discharges the aligned-word premise. -/
theorem alignedRead : AlignedRead := fun _ _ h => Fmt.readable_word h

private theorem alignedAddress {a : BitVec 64} (h : Memchr.aligned a) : a &&& ~~~(7#64) = a := by
  change a.setWidth 8 &&& 7#8 = 0#8 at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
  have masks : ∀ j : Fin 64, (7#64).getLsbD j = decide (j.val < 3) ∧
      (7#8).getLsbD j = decide (j.val < 3) := by decide +kernel
  obtain ⟨mask, small⟩ := masks ⟨i, hi⟩
  change (7#64).getLsbD i = decide (i < 3) at mask
  change (7#8).getLsbD i = decide (i < 3) at small
  rw [mask]
  by_cases bits : i < 3
  · have hit := congrArg (fun b : BitVec 8 => b.getLsbD i) h
    have eight : i < 8 := by omega
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, small, bits, eight, decide_true,
      Bool.true_and, Bool.and_true, BitVec.getLsbD_zero] at hit
    rw [hit]; rfl
  · simp only [bits, decide_false, Bool.not_false, hi, decide_true, Bool.and_true]

theorem stringPiece (_aligned : AlignedRead) {m p bs} (nonnull : 0 < p.toNat)
    (s : ProvableZdr.Llama2c.CString m p bs) : Scan.Piece m p bs :=
  ⟨nonnull, s⟩

/-- An ordinary %s searches up to INT_MAX and stops at the operand's first NUL. -/
theorem stringSpan {m p bs n} (h : Scan.Piece m p bs) (fits : bs.length < n) :
    Memchr.Span m p n bs.length 0 := by
  refine ⟨Nat.le_of_lt fits, fun i hi _ => h.readByte i (by omega), fun i hi a _ => h.words i hi a, ?_, ?_⟩
  · intro i hi
    rw [h.byte i (by omega), List.getElem_append_left hi]
    intro zero
    have eq : bs[i] = 0 := UInt8.toBitVec_inj.mp (zero.trans rfl)
    exact h.str.1 (eq ▸ List.getElem_mem hi)
  · intro _
    rw [h.byte _ (by omega)]
    simp

structure StringScanCall extends Call where
  bytes : Bytes

def stringScanSpec : FnSpec KernelData where
  Ctx := StringScanCall
  pre c v m := c.Holds v m ∧ c.Returnable ∧ StackWords.Room 5 c.toCall ∧
    word v 6 = 0x7fffffff#64 ∧ c.bytes.length < 0x7fffffff ∧ Scan.Piece m (word v 7) c.bytes ∧
    ∀ j : Strnlen.Slot, j ≠ 0 → Apart m (word v 7) (c.bytes.length + 1) (StackWords.slot c.toCall j) 8
  post c o := c.Returns o ∧ word o.values 0 = BitVec.ofNat 64 c.bytes.length ∧
    ∃ extra, o.store = StackWords.save c.toCall (Strnlen.finalSpills ⟨c.toCall, c.bytes.length⟩ extra) c.mem

theorem stringScanWithin : SatisfiesWithin image "strnlen" stringScanSpec (fun c => 9 * c.bytes.length + 71) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,room,count,fits,piece,sep⟩
  change StringScanCall at c
  let d : Strnlen.Context := ⟨c.toCall, c.bytes.length⟩
  have size : Strnlen.count d = 0x7fffffff := congrArg BitVec.toNat count
  have lt : d.stop < Strnlen.count d := size ▸ fits
  have apart (j : Strnlen.Slot) (hj : j ≠ 0) (i : Nat) (hi : i ≤ d.stop) :
      Apart c.mem (Strnlen.start d + BitVec.ofNat 64 i) 1 (StackWords.slot d.toCall j) 8 := by
    have low := piece.low
    have addr := toNat_add_ofNat low (show i < c.bytes.length + 1 by change i ≤ c.bytes.length at hi; omega)
    change i ≤ c.bytes.length at hi
    change Apart c.mem (word c.args 7 + BitVec.ofNat 64 i) 1 (StackWords.slot c.toCall j) 8
    apply Apart.symm
    apply (sep j hj).symm.sub low <;> rw [addr] <;> omega
  have data : Strnlen.Data d := ⟨stringSpan piece lt, fun i hi _ j hj => apart j (by simp at hj; rcases hj with rfl|rfl|rfl <;> decide) i hi,
    fun _ _ _ i _ hi _ => apart 5 (by decide) i hi⟩
  obtain ⟨t,o,entry,run,abi,ax,stores⟩ := Strnlen.within d c.args c.mem ⟨⟨rfl,rfl⟩,ret,room,data⟩
  have nz : Strnlen.start d + BitVec.ofNat 64 d.stop ≠ 0 := by
    have e := toNat_add_ofNat piece.low (show c.bytes.length < c.bytes.length + 1 by omega)
    have pos := piece.nonnull
    intro zero
    change word c.args 7 + BitVec.ofNat 64 c.bytes.length = 0 at zero
    rw [zero] at e
    simp at e
    omega
  exact ⟨t,o,entry,run,abi,ax.trans (Strnlen.result_length d (Nat.le_of_lt lt) (fun _ => nz)),stores⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
