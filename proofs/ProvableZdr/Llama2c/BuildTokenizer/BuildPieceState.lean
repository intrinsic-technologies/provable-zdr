import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordFile
import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceStack
import ProvableZdr.Llama2c.BuildTokenizer.DataLimit

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

/-- At the piece request the length and score have already been read. The
    only NULL vocabulary base still reachable occurs at the first record. -/
structure PieceState (e : OpenEnv) (pages : ReadFileVector.Pages) (caller : Call) (keep : List Range)
    (t : Tables) (fp : Ptr) (i left : Nat) (H : HeapState) (v : Regs) (m : KernelData) : Prop where
  inside : i<32000
  regs : RecordRegs caller i fp e.tp v
  heap : HeapHere e.env H e.tp keep m caller.rsp 32712 56
  file : RecordFile e pages H m fp (filePos i+8) left
  length : recordLen v m=BitVec.ofNat 32 (bytesAt i)
  vocabField : memLoad m (word v 5) 64=t.vocab
  scoreField : memLoad m (word v 5+8) 64=t.scores
  scores : (t.scores,128000)∈H.allocs
  score : memLoad m (t.score i) 32=scoreAt i
  records : (i=0 ∧ t.vocab=0) ∨ Records t H m i

theorem PieceState.acrossMalloc {e pages caller keep t fp i left H v m w o H'}
    (h : PieceState e pages caller keep t fp i left H v m)
    (layout : Llama2c.ReadCheckpoint.StdioLayout e.env e.tp caller.rsp 32712 56)
    (fixed : ∀ x∈FileHeap.staticRanges,x∈keep) (stack : (caller.rsp-1056,1112)∈keep)
    (args : Allocation.piece.args ⟨v,m⟩ w)
    (post : HeapPost ⟨Allocation.piece.call ⟨v,m⟩ w,e.env,H,e.tp,keep⟩ o H')
    (payload : BytesKept (Allocation.piece.call ⟨v,m⟩ w).mem o.store H.allocs)
    (survive : ∀ x∈H.allocs,x∈H'.allocs) :
    PieceState e pages caller keep t fp i left H' o.values o.store ∧
      word o.values 14=t.cell i ∧ word o.values 15=BitVec.ofNat 64 (bytesAt i) := by
  have here := h.heap
  have r := h.regs
  have fr := KeptBytes.store m (slot v) (0x404499#64)
  have loc (x : Range) (hx : x∈[(slot v,8)]) : InWindow caller.rsp 32712 0 x := by
    obtain rfl := List.mem_singleton.mp hx; exact ⟨1056,by decide,by change 8≤1056+0; decide,r.guard⟩
  have next := here.kept fr r.guardIn
  have atGuard := h.file.afterStack layout here.inv here.sys here.window fr loc
  have file := atGuard.afterMalloc layout next.inv post payload survive fixed
  have saved := mainAllocationsStack layout here.inv here.window fr r.guardIn
  have heap := mainHeapFromPost layout next post (survive _ h.scores)
  obtain ⟨regs,cell,len⟩ := r.afterMalloc args post
  have sameSp : word o.values 4=word v 4 := regs.stack.trans r.stack.symm
  have sameBp : word o.values 5=word v 5 := regs.object.trans r.object.symm
  have object : word v 5=word v 4+BitVec.ofNat 64 448 := by rw [r.stack,r.object]; bv_omega
  have second : word v 5+8=word v 4+BitVec.ofNat 64 456 := by rw [r.stack,r.object]; bv_omega
  have all (a : Range) (ha : a∈H.allocs) (j : Nat) (hj : j<a.2) :=
    (payload a ha j hj).trans (saved a ha j hj)
  refine ⟨⟨h.inside,regs,heap,file,?_,?_,?_,survive _ h.scores,?_,h.records.imp id
    (fun old => old.acrossHeap post.inv survive all)⟩,?_,?_⟩
  · unfold recordLen; rw [sameSp]
    exact (r.mallocLoad here.window stack post 12 32 (by decide) (by decide)).trans h.length
  · rw [sameBp,object]; exact (r.mallocLoad here.window stack post 448 64 (by decide) (by decide)).trans (object ▸ h.vocabField)
  · rw [sameBp,second]; exact (r.mallocLoad here.window stack post 456 64 (by decide) (by decide)).trans (second ▸ h.scoreField)
  · exact (FileHeap.fieldKept (off:=4*i) (bits:=32) all h.scores (by have := h.inside; omega)).trans h.score
  · rw [cell]; unfold recordSlot Tables.cell; rw [h.vocabField,r.offset,(recordIndex h.inside).1]
  · rw [len,h.length]
    apply BitVec.eq_of_toNat_eq
    have bound := (recordBytes h.inside).2.1
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega

end ProvableZdr.Llama2c.BuildTokenizer.Build
