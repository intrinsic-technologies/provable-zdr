import ProvableZdr.Llama2c.Musl.Fmt.Print.DigitBytes
import ProvableZdr.Llama2c.Musl.Stdio.WriteSource

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86Proofs LinuxUser LinuxUserProofs Stdio

/-- The actual pointer and count passed to __fwritex, interpreted by the
same byte vector that the FILE and terminal writer contracts consume. -/
def chunk (m : KernelData) (ptr : BitVec 64) (len : Nat) :=
  WriteRequest.chunk m ⟨ptr.toNat,len⟩

theorem chunk_eq {m p bs} (data : ∀ i (hi : i<bs.length), memLoad m (p+u64 i) 8=bs[i].toBitVec) :
    chunk m p bs.length=bs := by
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i _ hi
    simp only [chunk,WriteRequest.chunk,List.getElem_ofFn,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact UInt8.toBitVec_inj.mp (data i hi)

theorem stringChunk {m p bs} (h : ProvableZdr.Llama2c.CString m p bs) : chunk m p bs.length=bs := by
  apply chunk_eq
  intro i hi
  have val := h.2.2 i (by simp; omega)
  rwa [List.getElem_append_left hi] at val

theorem DigitBytes.chunk_eq {m p bs} (h : DigitBytes m p bs) : chunk m p bs.length=bs :=
  Print.chunk_eq h.atByte

theorem chunkZero (m : KernelData) (p : BitVec 64) : chunk m p 0=[] := rfl

theorem chunkKept {m m' p n W} (k : KeptBytes m m' W) (low : p.toNat+n≤Memory.userLimit)
    (away : ∀ w∈W, Apart m p n w.1 w.2) : chunk m' p n=chunk m p n := by
  unfold chunk WriteRequest.chunk
  congr 1
  funext i
  congr 1
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have bound : i.val<n := i.isLt
  have addr := toNat_add_ofNat low bound
  apply k.load (by change _+1≤_; omega)
  intro w hw
  apply Apart.symm; apply (away w hw).symm.sub low <;> omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
