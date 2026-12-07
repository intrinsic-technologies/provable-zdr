import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordReturn
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordGuard
import ProvableZdr.Llama2c.BuildTokenizer.BuildTableFile
import ProvableZdr.Llama2c.BuildTokenizer.BuildPieceOperands

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout RegularFileRoom)
open Calls.Tokenizer

/-- The machine stores malloc's return in the live table before entering
    fread. That store preserves both the heap and the tokenizer cursor,
    including when the piece allocation returned zero. -/
theorem PieceReturned.afterPointer {e pages caller keep t fp i left old before H v m rs}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (cell : word v 14≠0) :
    let k := Field.piece.store v m
    HeapHere e.env H e.tp keep k caller.rsp 32712 56 ∧ RecordFile e pages H k fp (filePos i+8) left := by
  rcases h.tableStore layout.codeEq with absent|⟨_,_,records,_⟩
  · exact (cell absent.1).elim
  have heap := h.state.heap
  have inv := heap.inv
  have inside := h.state.inside
  have bound := (FileHeap.allocationAccess inv records.vocab).1.1
  have at_ : (t.cell i).toNat=t.vocab.toNat+8*i := toNat_add_ofNat bound (by omega : 8*i<256000)
  have part : Within (word v 14,8) (t.vocab,256000) := by
    rw [h.slot]; change t.vocab.toNat≤(t.cell i).toNat ∧ (t.cell i).toNat+8≤t.vocab.toNat+256000; omega
  have data : FileHeap.Foreign e.env 0x416fa0 0x1220 := ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩
  have tp : FileHeap.Foreign e.env e.tp 8 := by rw [layout.tpEq]; exact ⟨_,layout.dataSeg,by decide,by decide⟩
  have safe := allocSafe inv records.vocab part (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ part
    (alloc_foreign inv records.vocab tp).symm) (Nat.le_trans part.2 bound)
  have fr : KeptBytes m (Field.piece.store v m) [(word v 14,8)] := KeptBytes.store m (word v 14) (word v 0)
  have own := (h.state.file.streams.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self).2.1
  have gap := apartMembers (Calloc.allocs_disjoint inv) own records.vocab (fun eq =>
    (by decide : allocationBytes≠256000) (congrArg Prod.snd eq))
  exact ⟨heap.keptSafe (initOfAlloc inv records.vocab) fr (fun y hy => List.mem_singleton.mp hy ▸ safe),
    h.state.file.afterTable inv heap.sys heap.window.injective layout.codeEq data records.vocab gap fr
      (fun y hy => List.mem_singleton.mp hy ▸ part)⟩

/-- A nonnull malloc result supplies exactly the frozen 1–27 byte request;
    the extra owned byte for the terminator lies outside this fread. -/
theorem PieceReturned.enteredRead {e pages caller keep t fp i left old before H v m rs w}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (cell : word v 14≠0) (nonnull : word v 0≠0)
    (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (limits : ∀ x∈H.allocs,x.1.toNat+x.2≤AddressSpace.userAddressLimit) (issued : ReadArgs .piece v w m) :
    EnteredItem e pages H caller (readCtx .piece v w m) keep (filePos i+8) left := by
  let d := readCtx .piece v w m
  obtain ⟨heap,file⟩ := h.afterPointer layout cell
  obtain ⟨here,atGuard,geo,win,ret,fs,df,sp⟩ := h.state.regs.enterRead (by intro eq; cases eq) file heap layout issued
  obtain ⟨_,own,rep,_⟩ := atGuard.streams.heapFiles ⟨Fread.fp d,.tokenizer⟩ List.mem_cons_self
  obtain ⟨length,absent|⟨_,dstOwn,_,_⟩⟩ := h.destination
  · exact (nonnull absent).elim
  have inside := h.state.inside
  obtain ⟨pos,small,pieceLen,_⟩ := recordBytes inside
  have size : Fread.size d=BitVec.ofNat 64 (bytesAt i) := issued.size.trans length
  have num : (Fread.size d).toNat=bytesAt i := by rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have dst : Fread.dst d=word v 0 := issued.dst
  change (word v 0,(piece i).length+1)∈H.allocs at dstOwn
  rw [pieceLen] at dstOwn
  have sub : Within (Fread.dst d,(Fread.size d).toNat) (word v 0,bytesAt i+1) := by
    rw [dst,num]; exact ⟨Nat.le_refl _,Nat.add_le_add_left (by omega) _⟩
  have gap := apartMembers (Calloc.allocs_disjoint here.inv) dstOwn own (fun eq => by
    have ne : bytesAt i+1≠allocationBytes := by change bytesAt i+1≠1264; omega
    exact ne (congrArg Prod.snd eq))
  have different : word v 0≠Fread.fp d := by
    change (word v 0).toNat+(bytesAt i+1)≤(Fread.fp d).toNat ∨ (Fread.fp d).toNat+1264≤(word v 0).toNat at gap
    intro eq; rw [eq] at gap; omega
  have room := RegularFileRoom.ofAllocation win (by decide : 8≤1112) geo here.inv (.inr rfl) rep own dstOwn different sub
  have data : FileHeap.Foreign e.env 0x416fa0 0x1220 := ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩
  have destData := NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (alloc_foreign here.inv dstOwn data).symm
  have spN : d.rsp.toNat=caller.rsp.toNat-1056 := by rw [sp]; exact heap.window.at_ (k:=1056) (by decide)
  have low := heap.window.low
  have nonzero : Fread.size d≠0 := by intro z; rw [z] at num; change 0=bytesAt i at num; omega
  have guard : GuardedRead e pages H caller d keep (filePos i+8) left := ⟨here,atGuard,geo,win,ret,fs,df,sp⟩
  refine ⟨guard,room,guard.safeAllocation dstOwn sub,?_⟩
  exact atGuard.item (c:=d) geo room here.inv here.sys here.errno inode fs (room.entry issued.one nonzero) ret df
    (by omega) destData (limits _ own) (Nat.le_trans sub.2 (limits _ dstOwn)) (by omega)

theorem PieceReturned.readItem {e pages caller keep t fp i left old before H v m rs w}
    (h : PieceReturned e pages caller keep t fp i left old before H v m rs)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56) (cell : word v 14≠0) (nonnull : word v 0≠0)
    (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (limits : ∀ x∈H.allocs,x.1.toNat+x.2≤AddressSpace.userAddressLimit) (issued : ReadArgs .piece v w m) :
    File.Item (readCtx .piece v w m) e.streams.tok (filePos i+8) left pages Spec.Llama2c.tokBytes.toList e.initial :=
  (h.enteredRead layout cell nonnull inode stack limits issued).item

end ProvableZdr.Llama2c.BuildTokenizer.Build
