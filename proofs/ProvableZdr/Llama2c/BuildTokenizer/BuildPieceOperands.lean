import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPiece

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls Calls.Tokenizer

/-- The first vocabulary store either reaches address zero at record zero,
    or writes a complete, mapped pointer cell of the original array. -/
theorem PieceReturned.tableStore {e pages caller keep t fp i left old before H v m rs}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs) (code : e.env.code=Img.code) :
    (word v 14=0 ∧ i=0 ∧ t.vocab=0 ∧ (Memory.space m).mappingAt? 0=none) ∨
    (word v 14≠0 ∧ Field.piece.room v m ∧ Records t H m i ∧
      t.ptr (Field.piece.store v m) i=word v 0) := by
  rcases h.state.records with ⟨zero,base⟩ | records
  · left
    exact ⟨by rw [h.slot]; unfold Tables.cell; rw [zero,base]; rfl,zero,base,h.state.file.zero⟩
  obtain ⟨rd,wr⟩ := FileHeap.allocationAccess h.state.heap.inv records.vocab
  have cap := rd.1
  have bound := h.state.inside
  have addr : (t.cell i).toNat=t.vocab.toNat+8*i := toNat_add_ofNat cap (by omega : 8*i<256000)
  have nz : t.vocab≠0 := Mallocng.Free.alloc_nonzero h.state.heap.inv records.vocab
  have nzCell : t.cell i≠0 := by
    intro eq
    have lo : t.vocab.toNat≠0 := fun hz => nz (BitVec.eq_of_toNat_eq hz)
    rw [eq] at addr; change 0=t.vocab.toNat+8*i at addr; omega
  have write : Writable Img.code m (t.cell i) 8 := code ▸ wr.sub (by omega) (by omega)
  right; refine ⟨h.slot ▸ nzCell,(show Writable Img.code m (word v 14) 8 from h.slot ▸ write),records,?_⟩
  unfold Tables.ptr Field.store; rw [h.slot]
  exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ write

/-- A non-NULL piece return owns both the fread destination and its final
    terminator byte. NULL selects the zero-destination fread arm even if the
    vocabulary array itself exists. -/
theorem PieceReturned.destination {e pages caller keep t fp i left old before H v m rs}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs) :
    Field.piece.size v=BitVec.ofNat 64 (bytesAt i) ∧
    (Field.piece.dst v m=0 ∨
      (Field.piece.dst v m≠0 ∧ (Field.piece.dst v m,(piece i).length+1)∈H.allocs ∧
       Writable e.env.code m (Field.piece.dst v m) (bytesAt i+1) ∧
       ∀ j<i,t.ptr m j≠Field.piece.dst v m)) := by
  have bound := h.state.inside
  refine ⟨?_,?_⟩
  · change ((word v 15).setWidth 32).signExtend 64=_
    rw [h.length,show (BitVec.ofNat 64 (bytesAt i)).setWidth 32=BitVec.ofNat 32 (bytesAt i) by
      apply BitVec.eq_of_toNat_eq
      have := (recordBytes bound).2.1
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]; omega]
    exact (pieceSizeWord bound).1
  rcases h.allocation with fail | ⟨ok,_⟩
  · exact .inl fail.1
  right
  refine ⟨ok.1,?_,ok.2.2.2,h.fresh ok.1⟩
  rw [(recordBytes bound).2.2.1,ok.2.1]; exact List.mem_cons_self

end ProvableZdr.Llama2c.BuildTokenizer.Build
