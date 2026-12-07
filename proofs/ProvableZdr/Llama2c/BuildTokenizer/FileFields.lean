import ProvableZdr.Llama2c.BuildTokenizer.FileHistory
import ProvableZdr.Llama2c.BuildTokenizer.FileWord

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio
open Spec.Llama2c Calls.Tokenizer Build

private theorem fits {i : Nat} (inside : i<32000) : filePos i+8+bytesAt i≤tokBytes.size :=
  (Frozen.entries.atCursor inside).fits

theorem Progress.header {c m id pages initial} (h : Progress c m (Fread.size c) id 0 pages tokBytes.toList initial)
    (size : Fread.size c=4) : memLoad m (Fread.dst c) 32=27 := by
  rw [←show BitVec.ofNat 32 (tokBytes.readLE 0 4)=27 by rw [Frozen.header]; rfl]
  exact loadedWord (by decide +kernel) (fun j hj => h.destination j (by rw [size]; exact hj))

theorem Progress.score {c m id pages initial i} (inside : i<32000)
    (h : Progress c m (Fread.size c) id (filePos i) pages tokBytes.toList initial)
    (size : Fread.size c=4) : memLoad m (Fread.dst c) 32=scoreAt i := by
  have fit := fits inside
  apply loadedWord (by omega)
  intro j hj; exact h.destination j (by rw [size]; exact hj)

theorem Progress.length {c m id pages initial i} (inside : i<32000)
    (h : Progress c m (Fread.size c) id (filePos i+4) pages tokBytes.toList initial)
    (size : Fread.size c=4) : memLoad m (Fread.dst c) 32=BitVec.ofNat 32 (bytesAt i) := by
  have fit := fits inside
  apply loadedWord (by omega)
  intro j hj; exact h.destination j (by rw [size]; exact hj)

/-- The final fread supplies exactly the frozen piece, including every UTF-8
    byte. Block 19 writes the following NUL into the separately reserved byte. -/
theorem Progress.pieceBytes {c m id pages initial i} (inside : i<32000)
    (h : Progress c m (Fread.size c) id (filePos i+8) pages tokBytes.toList initial)
    (size : (Fread.size c).toNat=bytesAt i) :
    ∀ j (hj : j<(piece i).length), memLoad m (Fread.dst c+BitVec.ofNat 64 j) 8=(piece i)[j].toBitVec := by
  intro j hj
  have len := (recordBytes inside).2.2.1
  have fit := fits inside
  have index : filePos i+8+j<tokBytes.size := by omega
  have rd := h.destination j (by rw [size]; omega)
  have lookup (d : Prelude.Bytes.Chunked) (p j n : Nat) (sj : p+j<d.size) (ij : j<n) :
      (d.toListFrom p n)[j]'(by rw [chunked_toListFrom_length]; exact ij)=d.toList.getD (p+j) 0 := by
    simp [Prelude.Bytes.Chunked.toList,Prelude.Bytes.Chunked.toListFrom,List.getD_eq_getElem?_getD,sj]
  rw [←lookup tokBytes (filePos i+8) j (bytesAt i) index (by omega)] at rd
  exact rd

end ProvableZdr.Llama2c.BuildTokenizer.File
