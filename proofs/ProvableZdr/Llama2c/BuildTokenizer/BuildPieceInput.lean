import ProvableZdr.Llama2c.BuildTokenizer.BuildPiecePointerFrame
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordLoads

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng Calls.Tokenizer
open Llama2c.ReadCheckpoint (StdioLayout)
set_option maxRecDepth 6000

structure PieceInput (t : Tables) (H : HeapState) (c caller : Call) (i : Nat) : Prop where
  prior : Records t H c.mem i
  pointer : t.ptr c.mem i=Fread.dst c
  owned : (Fread.dst c,(piece i).length+1)∈H.allocs
  fresh : ∀ j<i,t.ptr c.mem j≠Fread.dst c
  size : (Fread.size c).toNat=bytesAt i
  score : memLoad c.mem (t.score i) 32=scoreAt i
  length : memLoad c.mem (caller.rsp-1036) 32=BitVec.ofNat 32 (bytesAt i)
  vocab : memLoad c.mem (caller.rsp-600) 64=t.vocab
  scores : memLoad c.mem (caller.rsp-592) 64=t.scores

/-- Both stores before the actual read are accounted for. The vocabulary
    cell already contains malloc's result and earlier tokens remain intact. -/
theorem PieceReturned.input {e pages caller keep t fp i left old before H v m rs w}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (cell : word v 14≠0) (nonnull : word v 0≠0)
    (issued : ReadArgs .piece v w m)
    (g : EnteredItem e pages H caller (readCtx .piece v w m) keep (filePos i+8) left) :
    PieceInput t H (readCtx .piece v w m) caller i := by
  let d := readCtx .piece v w m
  let k := Field.piece.store v m
  have r := h.state.regs
  have heap := h.state.heap
  have inside := h.state.inside
  obtain absent|⟨_,_,oldRecords,put⟩ := h.tableStore layout.codeEq
  · exact (cell absent.1).elim
  obtain ⟨size,absent|⟨_,own,_,fresh⟩⟩ := h.destination
  · exact (nonnull absent).elim
  obtain ⟨atCell,_⟩ := h.afterPointer layout cell
  have fr0 : KeptBytes m k [(t.cell i,8)] := h.slot ▸ (show KeptBytes m k [(word v 14,8)] from KeptBytes.store _ _ (word v 0))
  obtain ⟨atTable,earlier,score⟩ := pointerFrame heap.inv heap.window.injective oldRecords inside fr0
  have fr : KeptBytes k d.mem [(Build.slot v,8)] := KeptBytes.store _ _ Field.piece.pc
  have payload := mainAllocationsStack layout atCell.inv atCell.window fr r.guardIn
  have records := atTable.acrossHeap g.heap.inv (fun _ hx => hx) payload
  have dst : Fread.dst d=word v 0 := issued.dst
  have sz : Fread.size d=BitVec.ofNat 64 (bytesAt i) := issued.size.trans size
  have num : (Fread.size d).toNat=bytesAt i := by
    have bound := (recordBytes inside).2.1; rw [sz,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ptr : t.ptr d.mem i=t.ptr k i :=
    FileHeap.fieldKept (off:=8*i) (bits:=64) payload oldRecords.vocab (by change 8*i+8≤256000; omega)
  have tableSub := cellWithin heap.inv oldRecords.vocab inside
  have tableLow := (FileHeap.allocationAccess heap.inv oldRecords.vocab).1.1
  have stack {j bits : Nat} (depth : j≤1048) (fit : bits/8≤j+56) :
      memLoad d.mem (caller.rsp-BitVec.ofNat 64 j) bits=memLoad m (caller.rsp-BitVec.ofNat 64 j) bits := by
    refine (r.guardLoad (m:=m) (c:=d) (f:=.piece) (w:=w) atCell.window rfl depth fit).trans ?_
    apply fr0.load (heap.window.readAt (k:=j) (by omega) fit).1
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    have within_ := HeapHere.within heap.window (x:=(caller.rsp-BitVec.ofNat 64 j,bits/8)) ⟨j,by omega,fit,rfl⟩
    exact heap.window.injective.apart (heap.window.readAt (k:=j) (by omega) fit).1 (Nat.le_trans tableSub.2 tableLow)
      (NumDisjoint.within within_ tableSub (alloc_foreign heap.inv oldRecords.vocab layout.stackForeign).symm)
  have tscore := (FileHeap.fieldKept (off:=4*i) (bits:=32) payload oldRecords.scores (by change 4*i+4≤128000; omega)).trans
    (score.trans h.state.score)
  have len : memLoad m (caller.rsp-1036) 32=BitVec.ofNat 32 (bytesAt i) := r.lengthAddr ▸ h.state.length
  have base : memLoad m (caller.rsp-600) 64=t.vocab := r.object ▸ h.state.vocabField
  have second : word v 5+8=caller.rsp-592 := by rw [r.object]; bv_omega
  exact ⟨records,ptr.trans (put.trans dst.symm),dst ▸ own,
    fun j hj => by rw [atTable.pointerKept payload hj,earlier j hj,dst]; exact fresh j hj,num,tscore,
    (stack (j:=1036) (bits:=32) (by decide) (by decide)).trans len,
    (stack (j:=600) (bits:=64) (by decide) (by decide)).trans base,
    (stack (j:=592) (bits:=64) (by decide) (by decide)).trans (second ▸ h.state.scoreField)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
