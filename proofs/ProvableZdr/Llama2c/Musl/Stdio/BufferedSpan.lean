import ProvableZdr.Llama2c.Musl.Fn.MemchrSpan
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Musl's null cursor pair represents an empty FILE window. Any byte in
    the window puts its first address in stdin's non-null static buffer. -/
theorem bufferedSourceNeZero {m xs} (file : FileRep m stdin .stdin) (bytes : BufferedBytes m xs)
    (nonempty : xs ≠ []) : field m stdin 8 64 ≠ 0 := by
  intro zero
  rcases file.readBounds with ⟨_,last⟩ | ⟨lower,_,_⟩
  · have extent := bytes.extent
    rw [zero,last] at extent
    have positive := List.length_pos_iff.mpr nonempty
    change 0 = 0 + xs.length at extent
    omega
  · rw [zero] at lower
    exact absurd lower (by decide)

/-- Supply the machine memchr contract from the bytes actually buffered,
    including a missing LF when a refill split the line. -/
theorem bufferedSpan {m : KernelData} {xs : List UInt8} (window : BufferedBytes m xs)
    (nonempty : xs ≠ []) :
    Memchr.Span m (field m stdin 8 64) xs.length (xs.idxOf 10) 10 := by
  have read := window.readable nonempty
  have limit : xs.idxOf 10 ≤ xs.length := List.idxOf_le_length
  have sub (i n : Nat) (hi : i < xs.length) (fits : i+n ≤ xs.length) :
      Readable m (field m stdin 8 64+BitVec.ofNat 64 i) n := by
    have addr := toNat_add_ofNat read.1 hi
    apply read.sub <;> omega
  refine ⟨limit, fun i _ hi => sub i 1 hi (by omega),
    fun i _ _ fits => sub i 8 (by omega) fits, ?_, ?_⟩
  · intro i hi matchByte
    have matchVal : xs[i]'(by omega) = 10 := UInt8.toBitVec_inj.mp
      ((window.bytes i (by omega)).symm.trans matchByte)
    have skipped := List.not_of_lt_findIdx (p := fun x : UInt8 => x == 10) hi
    simp [matchVal] at skipped
  · intro hi
    rw [window.bytes _ hi, List.getElem_idxOf hi]
    rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
