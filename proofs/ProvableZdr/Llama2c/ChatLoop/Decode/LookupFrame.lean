import ProvableZdr.Llama2c.ChatLoop.Decode.ScanInputs

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open Compute.Greedy (Site)

/-- The single optional store between token lookup and the scanf call. -/
def lookupWrites (s : Site) (bos : Bool) (v : Regs) : List Range := if bos then Bos.writes s v else []

theorem outsideLookup {v m ptr len} (r : Scan.Room v m) (away : Apart m ptr len (Scan.bottom v) 1224) (s : Site)
    (bos : Bool) : ∀ a∈lookupWrites s bos v, Apart m ptr len a.1 a.2 := by
  have slot := r.apartOut away (1120+72) 4 (by decide) (by decide)
  rw [Scan.plus v 72] at slot
  cases s <;> cases bos <;> simp [lookupWrites,Bos.writes,slot]

/-- The tokenizer and scanf destination pointers, as well as the tokenizer
    strings and rodata, must survive the BOS token save. -/
theorem lookupSlot {s bos v m n} (r : Scan.Room v m) (frame : KeptBytes m n (lookupWrites s bos v))
    (i : Nat) (end_ : i+8≤72) :
    Readable n (word v 4+BitVec.ofNat 64 i) 8 ∧
    memLoad n (word v 4+BitVec.ofNat 64 i) 64=memLoad m (word v 4+BitVec.ofNat 64 i) 64 := by
  have rd := r.readAt (1120+i) 8 (by omega) (by decide)
  have dj := r.apartAt (1120+i) 8 (1120+72) 4 (by omega) (by decide) (by decide) (by decide) (by omega)
  rw [Scan.plus] at rd
  rw [Scan.plus,Scan.plus] at dj
  refine ⟨frame.readable rd,frame.load rd.1 ?_⟩
  cases s <;> cases bos <;> simp [lookupWrites,Bos.writes,dj]

theorem savedToken {v m} (r : Scan.Room v m) :
    memLoad (Bos.save .subsequent v m) (word v 4+72) 32=(word v 1).setWidth 32 := by
  have wr := r.writeAt (1120+72) 4 (by decide) (by decide)
  rw [Scan.plus] at wr
  exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ wr

end ProvableZdr.Llama2c.ChatLoop.Decode
