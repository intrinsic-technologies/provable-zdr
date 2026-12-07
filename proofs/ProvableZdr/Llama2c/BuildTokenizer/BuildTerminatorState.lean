import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceReply
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainClose

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng Calls.Tokenizer
open Llama2c.ReadCheckpoint (StdioLayout openStaticKeep)
set_option maxRecDepth 6000

structure CompleteRecord (e : OpenEnv) (pages : ReadFileVector.Pages) (H : HeapState) (caller : Call)
    (keep : List Range) (t : Tables) (fp : Ptr) (n left : Nat) (v : Regs) (m : KernelData) : Prop where
  regs : RecordRegs caller n fp e.tp v
  heap : HeapHere e.env H e.tp keep m caller.rsp 32712 56
  file : RecordFile e pages H m fp (filePos n) left
  records : Records t H m n
  vocab : memLoad m (word v 5) 64=t.vocab
  scores : memLoad m (word v 5+8) 64=t.scores

theorem RecordRegs.advance {caller i fp tp v w} (r : RecordRegs caller i fp tp v)
    (offset : word w 3=BitVec.ofNat 64 (4*(i+1))) (next : RegistersKeptBut [0,2,3,19] v w) :
    RecordRegs caller (i+1) fp tp w := by
  have get (j : Nat) (hj : j<Reg.count) (keep : j∉([0,2,3,19] : List Nat)) := congrArg (Value.get 64) (next.get j hj keep)
  exact ⟨offset,(get 5 (by decide) (by decide)).trans r.object,(get 4 (by decide) (by decide)).trans r.stack,
    (get 12 (by decide) (by decide)).trans r.file,(get 13 (by decide) (by decide)).trans r.limit,
    (get 53 (by decide) (by decide)).trans r.fs,(congrArg (Value.get 1) (next.get 22 (by decide) (by decide))).trans r.df⟩

theorem AfterPiece.terminate {e pages H caller keep t fp i left v m w}
    (a : AfterPiece e pages H caller keep t fp i left v m) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (offset : word w 3=BitVec.ofNat 64 (4*(i+1))) (next : RegistersKeptBut [0,2,3,19] v w)
    (added : Records t H (memStore m (finalByte t m i) (0:BitVec 8)) (i+1)) :
    CompleteRecord e pages H caller keep t fp (i+1) left w (memStore m (finalByte t m i) (0:BitVec 8)) := by
  let p := t.ptr m i
  let n := (Calls.Tokenizer.piece i).length+1
  have own : (p,n)∈H.allocs := a.piece.owned
  have rd := (FileHeap.allocationAccess a.heap.inv own).1
  have addr : (finalByte t m i).toNat=p.toNat+(Calls.Tokenizer.piece i).length := toNat_add_ofNat rd.1 (Nat.lt_succ_self _)
  have sub : Within (finalByte t m i,1) (p,n) := by
    change p.toNat≤(finalByte t m i).toNat ∧ (finalByte t m i).toNat+1≤p.toNat+((Calls.Tokenizer.piece i).length+1)
    rw [addr]; omega
  have data : FileHeap.Foreign e.env 0x416fa0 0x1220 := ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩
  have tp : FileHeap.Foreign e.env e.tp 8 := by rw [layout.tpEq]; exact ⟨_,layout.dataSeg,by decide,by decide⟩
  have safe := allocSafe a.heap.inv own sub (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub
    (alloc_foreign a.heap.inv own tp).symm) (Nat.le_trans sub.2 rd.1)
  have fr := KeptBytes.store m (finalByte t m i) (0:BitVec 8)
  have small : (Calls.Tokenizer.piece i).length≤27 := (pieceSize i a.piece.inside).2.1
  have fileOwn := (a.file.streams.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self).2.1
  have gap := apartMembers (Calloc.allocs_disjoint a.heap.inv) fileOwn own (fun eq => by
    have bad := congrArg Prod.snd eq; change 1264=(Calls.Tokenizer.piece i).length+1 at bad; omega)
  have f := a.file.afterTable a.heap.inv a.heap.sys a.heap.window.injective layout.codeEq data own gap fr
    (fun _ hw => List.mem_singleton.mp hw ▸ sub)
  have r := a.regs.advance offset next
  have stack {k : Nat} (depth : k≤1048) :
      memLoad (memStore m (finalByte t m i) (0:BitVec 8)) (caller.rsp-BitVec.ofNat 64 k) 64=
        memLoad m (caller.rsp-BitVec.ofNat 64 k) 64 := by
    have read := (a.heap.window.readAt (k:=k) (n:=8) (by omega) (by omega)).1
    apply fr.load read
    intro y hy; obtain rfl := List.mem_singleton.mp hy
    exact a.heap.window.injective.apart read (Nat.le_trans sub.2 rd.1)
      (NumDisjoint.within (HeapHere.within a.heap.window ⟨k,by omega,by change 8≤k+56; omega,rfl⟩) sub
        (alloc_foreign a.heap.inv own layout.stackForeign).symm)
  refine ⟨r,a.heap.keptSafe (initOfAlloc a.heap.inv own) fr (fun _ hw => List.mem_singleton.mp hw ▸ safe),f,added,?_,?_⟩
  · rw [r.object]; exact (stack (k:=600) (by decide)).trans (a.regs.object ▸ a.piece.table)
  · have newBp : word w 5+8=caller.rsp-592 := by rw [r.object]; bv_omega
    have oldBp : word v 5+8=caller.rsp-592 := by rw [a.regs.object]; bv_omega
    rw [newBp]; exact (stack (k:=592) (by decide)).trans (oldBp ▸ a.scores)

theorem CompleteRecord.nextScore {e pages H caller keep t fp n left v m}
    (a : CompleteRecord e pages H caller keep t fp n left v m) (inside : n<32000) (acc : e.acct H n) :
    FieldState e pages H caller keep t fp n (filePos n) left v m :=
  ⟨inside,a.regs,a.heap,a.file,a.vocab,a.scores,a.records.scores,.inr a.records,acc⟩

theorem CompleteRecord.close {e pages H caller keep t fp left v m}
    (a : CompleteRecord e pages H caller keep t fp 32000 left v m) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (fixed : ∀ z∈openStaticKeep,z∈keep) (align : caller.rsp.toNat%16=8) :
    MainClose {e with heap:=H} caller v m keep :=
  ⟨layout,a.heap,fixed,a.regs.file ▸ a.file.streams,⟨left,a.regs.file ▸ a.file.cursor⟩,
    a.regs.stack,align,a.regs.fs,a.regs.df,a.file.timer⟩

/-- At the final-byte instruction, the exact machine successor establishes
    the next record state for either the back edge or the fclose branch. -/
theorem AfterPiece.finishAt {p e pages H caller keep t fp i left v m prior}
    (a : AfterPiece e pages H caller keep t fp i left v m) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (env : p.env=e.env)
    (use : ∀ w k, CompleteRecord e pages H caller keep t fp (i+1) left w k →
      p.holds (if i+1=32000 then .close else .score) (i+1) w k prior) : FinishAt p i v m prior t H :=
  ⟨a.piece,env ▸ a.heap.inv,a.heap.window.injective,fun w offset registers records =>
    use w _ (a.terminate layout offset registers records)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
