import ProvableZdr.Llama2c.ChatLoop.Decode.Bos
import ProvableZdr.Llama2c.ChatLoop.Decode.Frozen

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Musl.Stdio.Formats (ScanPiece)

noncomputable def scanBlock (s : Site) (bos : Bool) (v : Regs) (m : KernelData) : Thread KernelData :=
  if bos then Bos.block s false v m else Lookup.block s .plain v m

/-- Both copies of inlined decode arrive at the appropriate scanf call block
    with a pointer to the exact frozen piece class B2's scanf contract expects. -/
theorem prepare {v m base tok} (s : Site) (bound : (s.index v).toNat<32000)
    (slot : Readable m (word v 4+32) 8) (fromSlot : memLoad m (word v 4+32) 64=tok)
    (object : Readable m tok 8) (vocab : memLoad m tok 64=base) (table : Readable m base 256000)
    (text : CString m (memLoad m (base+BitVec.ofNat 64 (8*(s.index v).toNat)) 64) (Calls.Tokenizer.piece (s.index v).toNat))
    (wr : s=.subsequent → Writable Img.code m (word v 4+72) 4)
    (apart : ∀ r∈Bos.writes s v, Apart m (memLoad m (base+BitVec.ofNat 64 (8*(s.index v).toNat)) 64)
      ((Calls.Tokenizer.piece (s.index v).toNat).length+1) r.1 r.2) :
    let bos := Lookup.previous s v==1
    ∃ c : ScanPiece, ∃ w n, StepsLe Img.image 12 (Lookup.block s .index v m) (scanBlock s bos w n) ∧
      c.bytes=(if bos then strip (Calls.Tokenizer.piece (s.index v).toNat) else Calls.Tokenizer.piece (s.index v).toNat) ∧
      CString n (Filter.pointer s w) c.bytes ∧ ByteFrame s v w ∧
      n=(if bos then Bos.save s v m else m) ∧ KeptBytes m n (if bos then Bos.writes s v else []) ∧
      (let original := memLoad m (base+BitVec.ofNat 64 (8*(s.index v).toNat)) 64
       Filter.pointer s w=(if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec==32
         then original+1 else original)) := by
  dsimp only
  obtain ⟨c,bytes⟩ := pieceClass bound (Lookup.previous s v==1)
  obtain ⟨u,select,ptr,first⟩ := Lookup.select s bound slot fromSlot object vocab table rfl
  have str : CString m (Filter.pointer s u) (Calls.Tokenizer.piece (s.index v).toNat) := ptr ▸ text
  cases eq : Lookup.previous s v==1 with
  | false =>
    simp only [Lookup.branch,eq,Bool.false_eq_true,↓reduceIte] at select bytes
    exact ⟨c,u,m,select.mono (by decide),bytes,bytes ▸ str,first,rfl,KeptBytes.refl ..,by simpa using ptr⟩
  | true =>
    simp only [Lookup.branch,eq,↓reduceIte] at select bytes
    have sp : word u 4=word v 4 := congrArg (Value.get 64) first.kept.2.1
    have same : Bos.writes s u=Bos.writes s v := by cases s <;> simp [Bos.writes,sp]
    have store : Bos.save s u m=Bos.save s v m := by
      cases s with
      | initial => rfl
      | subsequent =>
        simp only [Bos.save,sp]
        rw [show word u 1=word v 1 from congrArg (Value.get 64) (first.token rfl)]
    obtain ⟨w,next,trimmed,last,selected⟩ := Bos.trim s str (sp ▸ wr) (by rw [ptr,same]; exact apart)
    rw [ptr] at selected
    exact ⟨c,w,Bos.save s u m,select.trans next,bytes,bytes ▸ trimmed,
      ⟨first.kept.trans last.kept,last.df.trans first.df,fun eq => (last.token eq).trans (first.token eq)⟩,
      store,same ▸ Bos.saved s u m,by simpa using selected⟩

end ProvableZdr.Llama2c.ChatLoop.Decode
