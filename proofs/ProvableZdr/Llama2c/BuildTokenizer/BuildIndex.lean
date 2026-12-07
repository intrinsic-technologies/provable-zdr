import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord
import ProvableZdr.Llama2c.BuildTokenizer.Records
import ProvableZdr.Llama2c.Calls.Tokenizer.Pieces
import ProvableZdr.Llama2c.Compute.Matmul.Arithmetic

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c Calls.Tokenizer
open Img.Fn.build_tokenizer

private theorem cursorAfter (d : Prelude.Bytes.Chunked) (n p : Nat) :
    cursor d (n+1) p=following d (cursor d n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => exact ih (following d p)

private theorem cursorEnds {d id p n stop} (h : Entries d id p n stop) : cursor d n p=stop := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

def bytesAt (i : Nat) := sizeAt tokBytes (filePos i)

theorem fileStart : filePos 0=4 := rfl

theorem fileNext (i : Nat) : filePos (i+1)=filePos i+8+bytesAt i := cursorAfter tokBytes i 4

theorem fileEnd : filePos 32000=tokLen := cursorEnds Frozen.entries

theorem recordBytes {i : Nat} (h : i<32000) : 0<bytesAt i ∧ bytesAt i≤27 ∧
    (piece i).length=bytesAt i ∧ (piece i).contains 0=false := by
  have v := Frozen.entries.atCursor h
  exact ⟨v.nonempty,v.bound,by simp [piece,pieceAt,bytesAt,filePos,Prelude.Bytes.Chunked.toListFrom],v.nulFree⟩

theorem pieceSizeWord {i : Nat} (inside : i<32000) :
    (BitVec.ofNat 32 (bytesAt i)).signExtend 64=BitVec.ofNat 64 (bytesAt i) ∧
    (BitVec.ofNat 32 (bytesAt i)+1).signExtend 64=BitVec.ofNat 64 (bytesAt i+1) := by
  have lim := (recordBytes inside).2.1
  have raw : BitVec.ofNat 32 (bytesAt i)+1=BitVec.ofNat 32 (bytesAt i+1) := (BitVec.ofNat_add ..).symm
  rw [raw]
  exact ⟨Compute.Matmul.signExtendIndex (by omega),Compute.Matmul.signExtendIndex (by omega)⟩

/-- The deployed index is a score-byte offset. Doubling it addresses the
    pointer slot, and adding four reaches the stop sentinel only for ID 31999. -/
theorem recordIndex {i : Nat} (inside : i<32000) :
    BitVec.ofNat 64 (4*i) <<< 1=BitVec.ofNat 64 (8*i) ∧
    BitVec.ofNat 64 (4*i)+4=BitVec.ofNat 64 (4*(i+1)) ∧
    ((128000:BitVec 64)=BitVec.ofNat 64 (4*i)+4 ↔ i+1=32000) := by
  have adv : BitVec.ofNat 64 (4*i)+4=BitVec.ofNat 64 (4*(i+1)) := by
    rw [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]; rfl
  refine ⟨?_,adv,?_⟩
  · rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 1=BitVec.ofNat 64 2 by rfl,←BitVec.ofNat_mul]
    congr 1; omega
  · rw [adv]
    constructor
    · intro eq
      have val := congrArg BitVec.toNat eq
      change 128000=HMod.hMod (4*(i+1)) (2^64) at val
      rw [Nat.mod_eq_of_lt (by omega)] at val; omega
    · intro eq; rw [eq]; rfl

/-- A successful piece finishes at the next record or at the sole fclose
    site; the resulting score offset is exactly four times the next index. -/
theorem advanceRecord {i : Nat} (inside : i<32000) (v : Regs) (m : KernelData) (s : Frames)
    (index : word v 3=BitVec.ofNat 64 (4*i)) (limit : word v 13=128000)
    (len : Readable m (word v 4+12) 4) (table : Readable m (word v 5) 8)
    (slotRead : Readable m (recordSlot v m) 8) (wr : Writable Img.image.code m (terminator v m) 1) :
    let mem := memStore m (terminator v m) (0:BitVec 8)
    ∃ w, (block 19 b19 v m s).blockStep Img.image=.next (if i+1=32000 then block 20 b20 w mem s else block 12 b12 w mem s) ∧
      word w 3=BitVec.ofNat 64 (4*(i+1)) ∧ RegistersKeptBut [0,2,3,19] v w := by
  obtain ⟨w,step,bx,kept⟩ := finishPiece v m s len table slotRead wr
  have ⟨_,advance,last⟩ := recordIndex inside
  rw [index,limit] at step
  simp only [last] at step
  exact ⟨w,step,by rw [bx,index,advance],kept⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
