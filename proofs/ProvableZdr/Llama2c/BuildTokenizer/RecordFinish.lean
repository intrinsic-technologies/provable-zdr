import ProvableZdr.Llama2c.BuildTokenizer.RecordFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer Mallocng Musl.Stdio Calls.Tokenizer
open ProvableZdr.Llama2c.Basic.Frame (Survives)

/-- Installing the terminator preserves all previously written string bytes. -/
theorem terminated {m : KernelData} {p : Ptr} {bs : List UInt8}
    (rd : Readable m p (bs.length+1)) (wr : Writable Img.image.code m (p+BitVec.ofNat 64 bs.length) 1)
    (inj : AllInjective m) (nz : 0∉bs)
    (raw : ∀ j (h : j<bs.length), memLoad m (p+BitVec.ofNat 64 j) 8=bs[j].toBitVec) :
    CString (memStore m (p+BitVec.ofNat 64 bs.length) (0:BitVec 8)) p bs := by
  have last := toNat_add_ofNat rd.1 (Nat.lt_succ_self bs.length)
  refine ⟨nz,(KeptBytes.store _ _ (0:BitVec 8)).readable rd,?_⟩
  intro j hj
  have hj' : j<bs.length+1 := by simpa using hj
  by_cases lt : j<bs.length
  · have loc := toNat_add_ofNat rd.1 (by omega : j<bs.length+1)
    have apart : Apart m (p+BitVec.ofNat 64 j) 1 (p+BitVec.ofNat 64 bs.length) 1 :=
      inj.apart (by have := rd.1; omega) wr.1 (.inl (show (p+BitVec.ofNat 64 j).toNat+1≤(p+BitVec.ofNat 64 bs.length).toNat by rw [loc,last]; omega))
    rw [memLoad_memStore_apart_kernel m _ (by have := rd.1; omega) apart,List.getElem_append_left lt]
    exact raw j lt
  · obtain rfl : j=bs.length := by omega
    rw [memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr]
    simp

/-- The actual full piece read in the new allocation, together with the
    earlier frozen records and the restored loop registers at block 19. -/
structure PieceRead (t : Tables) (H : HeapState) (v : Regs) (m : KernelData) (i : Nat) : Prop where
  inside : i<32000
  prior : Records t H m i
  index : word v 3=BitVec.ofNat 64 (4*i)
  limit : word v 13=128000
  readLength : Readable m (word v 4+12) 4
  length : recordLen v m=BitVec.ofNat 32 (bytesAt i)
  readTable : Readable m (word v 5) 8
  table : memLoad m (word v 5) 64=t.vocab
  owned : (t.ptr m i,(piece i).length+1)∈H.allocs
  fresh : ∀ j<i, t.ptr m j≠t.ptr m i
  score : memLoad m (t.score i) 32=scoreAt i
  bytes : ∀ j (h : j<(piece i).length), memLoad m (t.ptr m i+BitVec.ofNat 64 j) 8=(piece i)[j].toBitVec

abbrev finalByte (t : Tables) (m : KernelData) (i : Nat) := t.ptr m i+BitVec.ofNat 64 (piece i).length

theorem PieceRead.finish {t H v m i E} (h : PieceRead t H v m i) (inv : HeapInv E m H)
    (code : E.code=Img.image.code) (inj : AllInjective m) (s : Frames)
    (away : RecordsApart t m i [(finalByte t m i,1)])
    (cellApart : Apart m (t.cell i) 8 (finalByte t m i) 1)
    (scoreApart : Apart m (t.score i) 4 (finalByte t m i) 1) :
    let m' := memStore m (finalByte t m i) (0:BitVec 8)
    ∃ w, (block 19 b19 v m s).blockStep Img.image=.next (if i+1=32000 then block 20 b20 w m' s else block 12 b12 w m' s) ∧
      word w 3=BitVec.ofNat 64 (4*(i+1)) ∧ RegistersKeptBut [0,2,3,19] v w ∧ Records t H m' (i+1) := by
  have hi := h.inside
  have len := (recordBytes hi).2.2.1
  have slot : recordSlot v m=t.cell i := by unfold recordSlot; rw [h.table,h.index,(recordIndex hi).1]; rfl
  have term : terminator v m=finalByte t m i := by
    unfold terminator piecePtr finalByte; rw [slot,h.length,(pieceSizeWord hi).1,len]; rfl
  have vocab := (FileHeap.allocationAccess inv h.prior.vocab).1
  have scores := (FileHeap.allocationAccess inv h.prior.scores).1
  have cellAddr : (t.cell i).toNat=t.vocab.toNat+8*i := toNat_add_ofNat vocab.1 (by omega : 8*i<256000)
  have scoreAddr : (t.score i).toNat=t.scores.toNat+4*i := toNat_add_ofNat scores.1 (by omega : 4*i<128000)
  have cellRead : Readable m (t.cell i) 8 := vocab.sub (by omega) (by omega)
  have scoreRead : Readable m (t.score i) 4 := scores.sub (by omega) (by omega)
  obtain ⟨read,write⟩ := FileHeap.allocationAccess inv h.owned
  have last : (finalByte t m i).toNat=(t.ptr m i).toNat+(piece i).length :=
    toNat_add_ofNat read.1 (Nat.lt_succ_self _)
  rw [code] at write
  have wr : Writable Img.image.code m (finalByte t m i) 1 := write.sub (by omega) (by omega)
  obtain ⟨w,step,bx,kept⟩ := advanceRecord hi v m s h.index h.limit h.readLength h.readTable (slot ▸ cellRead) (term ▸ wr)
  rw [term] at step
  let m' := memStore m (finalByte t m i) (0:BitVec 8)
  have frame := KeptBytes.store m (finalByte t m i) (0:BitVec 8)
  have prior : Records t H m' i := h.prior.acrossWrites inv (Survives.ofKeptBytes frame) away
  have ptr : t.ptr m' i=t.ptr m i := memLoad_memStore_apart_kernel m _ cellRead.1 cellApart
  have score : memLoad m' (t.score i) 32=scoreAt i := (memLoad_memStore_apart_kernel m _ scoreRead.1 scoreApart).trans h.score
  have nz : 0∉piece i := by
    intro contains
    have eq : (piece i).contains 0=true := List.contains_iff_mem.mpr contains
    rw [(recordBytes hi).2.2.2] at eq; contradiction
  have entry : EntryAt t H m' i := ⟨ptr ▸ h.owned,ptr ▸ terminated read wr inj nz h.bytes,score⟩
  refine ⟨w,step,bx,kept,prior.put hi entry ?_⟩
  intro j hj
  have rd := (h.prior.operand inv hj).ptr
  have eq : t.ptr m' j=t.ptr m j := memLoad_memStore_apart_kernel m _ rd.1 (away.pointer j hj _ (List.mem_singleton.mpr rfl))
  rw [eq,ptr]; exact h.fresh j hj

end ProvableZdr.Llama2c.BuildTokenizer.Build
