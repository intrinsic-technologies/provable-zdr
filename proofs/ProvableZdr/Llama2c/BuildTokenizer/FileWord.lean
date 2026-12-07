import ProvableZdr.Llama2c.BuildTokenizer.BuildIndex
import X86Proofs.Program.ReadWrite.LE
import X86Proofs.Program.Entry

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Prelude.Bytes

private theorem bytewise (d : Chunked) (p n : Nat) :
    d.toListFrom p n=bytesLE n (d.readLEBytewise p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : d.toListFrom p (n+1)=d.getD p::d.toListFrom (p+1) n := by
      simp [Chunked.toListFrom,List.range'_succ]
    rw [first,Chunked.readLEBytewise,bytesLE]
    have bound := (d.getD p).toNat_lt
    congr 1
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat']; omega
    · rw [show ((d.getD p).toNat+256*d.readLEBytewise (p+1) n)/256=d.readLEBytewise (p+1) n by omega,ih]

/-- Bytewise and within-chunk decoder branches agree with the four actual
    file bytes, including a word crossing the embedded array's chunk boundary. -/
theorem wordBytes (d : Chunked) {p : Nat} (fit : p+4≤d.size) :
    d.toListFrom p 4=bytesLE 4 (d.readLE p 4) := by
  simp only [Chunked.readLE]
  split
  · rename_i within
    have span : min 4 (d.chunkSize-(d.base+p)%d.chunkSize)=4 := Nat.min_eq_left (by omega)
    rw [chunked_toListFrom_eq_read d (by omega) fit]
    simp only [chunkedRead,span,Nat.sub_self,bytesLE,List.append_nil]
  · exact bytewise ..

private theorem encodingSize (n x : Nat) : (bytesLE n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [bytesLE,ih]

private theorem encodingByte {n x i : Nat} (hi : i<n) :
    (bytesLE n x)[i]'(by rw [encodingSize]; exact hi)=UInt8.ofNat (x/256^i) := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [bytesLE]
    | succ i =>
      have h := ih (x:=x/256) (i:=i) (by omega)
      simpa only [bytesLE,List.getElem_cons_succ,Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm 256] using h

private theorem byteBound (d : Chunked) (p n : Nat) : d.readLEBytewise p n<2^(8*n) := by
  induction n generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have e := (d.getD p).toNat_lt
    have lim := ih (p+1)
    rw [Chunked.readLEBytewise,show 8*(n+1)=8*n+8 by omega,Nat.pow_add,show 2^8=256 by decide]
    omega

private theorem readBound (d : Chunked) (p n : Nat) : d.readLE p n<2^(8*n) := by
  simp only [Chunked.readLE]
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · exact byteBound ..

/-- A full item load assembles the numerical value used by the builder. -/
theorem loadedWord {d : Chunked} {m : KernelData} {dst : BitVec 64} {p : Nat} (fit : p+4≤d.size)
    (read : ∀ i<4, memLoad m (dst+BitVec.ofNat 64 i) 8=(d.toList.getD (p+i) 0).toBitVec) :
    memLoad m dst 32=BitVec.ofNat 32 (d.readLE p 4) := by
  have val := readBound d p 4
  have encoded := wordBytes d fit
  apply storedByte_injective (by decide)
  intro i hi
  rw [storedByte_memLoad m dst i hi]
  have h : i<4 := hi
  have hp : p+i<d.size := by omega
  have slice : (d.toListFrom p 4)[i]'(by simpa only [chunked_toListFrom_length] using h)=d.getD (p+i) := by
    simp [Chunked.toListFrom]
  have elem := congrArg (fun bs : List UInt8 => bs[i]?) encoded
  rw [List.getElem?_eq_getElem (by rw [chunked_toListFrom_length]; exact h),slice,
    List.getElem?_eq_getElem (by rw [encodingSize]; exact h),encodingByte h] at elem
  have raw : (memByte m (dst+BitVec.ofNat 64 i)).toBitVec=(d.getD (p+i)).toBitVec := by
    simpa [memLoad,Chunked.toList,Chunked.toListFrom,List.getD_eq_getElem?_getD,hp] using read i h
  have word : memByte m (dst+BitVec.ofNat 64 i)=d.getD (p+i) := congrArg UInt8.ofBitVec raw
  rw [word,Option.some.inj elem,storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt val,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

end ProvableZdr.Llama2c.BuildTokenizer.File
