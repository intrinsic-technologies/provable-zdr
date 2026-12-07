import ProvableZdr.Llama2c.BuildTokenizer.BuildFirstState
import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceRead
import ProvableZdr.Llama2c.ReadCheckpoint.FreadFileRoom
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (FreadFileRoom StdioLayout)
set_option maxRecDepth 6000

theorem GuardedRead.fileRoom {e pages H caller c keep pos left}
    (g : GuardedRead e pages H caller c keep pos left) : FreadFileRoom c 1112 .tokenizer := by
  obtain ⟨_,own,rep,_⟩ := g.file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self
  exact ⟨g.window,by decide,.inr rfl,rep,(FileHeap.allocationAccess g.heap.inv own).1,alloc_foreign g.heap.inv own g.layout.stackForeign⟩

theorem GuardedRead.nullBuffered {e pages H caller c keep pos left}
    (g : GuardedRead e pages H caller c keep pos left) (one : word c.args 2=1) (size : Fread.size c≠0)
    (null : Fread.dst c=0) (unread : left≠0) (low : VectorNull.LowPages (Memory.space c.mem)) :
    FreadNull.BufferedInput c := by
  have f := g.fileRoom
  have has : Fread.first c≠Fread.last c := by
    intro eq
    have span := g.file.cursor.range
    change (Fread.last c).toNat=(Fread.first c).toNat+left at span
    rw [eq] at span; omega
  refine ⟨f.entry one size,null,has,f.prefixRead,g.file.zero,g.file.timer,g.df,?_,low⟩
  intro tid cur
  obtain rfl := Option.some.inj (cur.symm.trans g.file.current)
  exact g.file.process

/-- When the FILE is empty, fread does not access the null destination
    during its prologue or its prefix-copy phase. -/
theorem GuardedRead.nullLayout {e pages H caller c keep pos}
    (g : GuardedRead e pages H caller c keep pos 0) (null : Fread.dst c=0) :
    Fread.first c=Fread.last c ∧ Fread.Layout c c.mem := by
  have eq : Fread.first c=Fread.last c := by
    apply BitVec.eq_of_toNat_eq
    exact (Nat.add_zero _ ▸ g.file.cursor.range).symm
  have cnt : (Fread.takeCount c).toNat=0 := by rw [Fread.takeCount,Fread.clipped_length,eq,BitVec.sub_self]; rfl
  refine ⟨eq,g.fileRoom.layout ?_ ?_ ?_ ?_⟩ <;> rw [null,cnt]
  · exact ⟨by decide,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · exact ⟨by decide,fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  · left; exact Nat.zero_le _
  · left; exact Nat.zero_le _

theorem GuardedRead.markedFile {e pages H caller c keep pos left}
    (g : GuardedRead e pages H caller c keep pos left) (one : word c.args 2=1) (size : Fread.size c≠0) :
    FileRep (Fread.marked c) (Fread.fp c) .tokenizer := by
  have f := g.fileRoom
  have entry := f.entry one size
  have frame := Fread.prepFrame c
  have rep := f.rep.ofFieldsWithFlags frame.space (by rw [Fread.prepField entry 0 32 (by decide) (by decide)]; exact f.rep.flags)
    (fun off bits h => Fread.prepField entry off bits h.2.1 h.2.2)
  exact Towrite.markedRep (WriteRequest.fileAccessOfSpace entry.file frame.space) rep

theorem FirstRecord.missingGuard {e pages H caller t fp left v m w}
    (a : FirstRecord e pages H caller t fp left v m) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (null : t.scores=0) (issued : ReadArgs .score v w m) :
    GuardedRead e pages H caller (readCtx .score v w m) (recordKeep caller) 4 left ∧
      Fread.dst (readCtx .score v w m)=0 := ⟨a.regs.enterRead (by intro eq; cases eq) a.file a.heap layout issued,
    issued.dst.trans (a.scoreNull null)⟩

theorem PieceReturned.missingGuard {e pages caller keep t fp i left old before H v m rs w}
    (a : PieceReturned e pages caller keep t fp i left old before H v m rs)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (cell : word v 14≠0) (null : word v 0=0)
    (issued : ReadArgs .piece v w m) :
    GuardedRead e pages H caller (readCtx .piece v w m) keep (filePos i+8) left ∧
      Fread.dst (readCtx .piece v w m)=0 := by
  obtain ⟨heap,file⟩ := a.afterPointer layout cell
  exact ⟨a.state.regs.enterRead (by intro eq; cases eq) file heap layout issued,issued.dst.trans null⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
