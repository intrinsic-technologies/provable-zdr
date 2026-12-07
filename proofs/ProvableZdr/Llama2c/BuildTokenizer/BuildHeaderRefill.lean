import ProvableZdr.Llama2c.BuildTokenizer.BuildHeaderRead
import ProvableZdr.Llama2c.BuildTokenizer.FilePersistent
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadWindow

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout OpenAllocation RegularRefillState)

/-- All partial histories of the first tokenizer fread. FD 4 continues to
    select the frozen inode after the vector read, the scalar fallback and
    a short copy. The only numerical upper bounds use Linux TASK_SIZE. -/
theorem MainHeader.freadItem {e caller c v m rs H pages w}
    (h : MainHeader e caller c v m rs) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (file : RecordFile e pages H m (word v 0) 0 0) (alloc : OpenAllocation e.env m (word v 0))
    (tls : ErrnoOk e.env m e.tp) (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word v 0).toNat+1264≤AddressSpace.userAddressLimit)
    (args : ReadArgs .header v w m) :
    File.Item (readCtx .header v w m) e.streams.tok 0 0 pages Spec.Llama2c.tokBytes.toList e.initial := by
  let d := readCtx .header v w m
  obtain ⟨room,kernel,ret,df,timer,cursor⟩ := h.readRoomCursor layout file alloc args
  have fp : Fread.fp d=word v 0 := args.file
  have fs : word d.args 53=e.tp := (congrArg Prod.fst args.controls).trans h.regs.fs
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [h.regs.stack]; bv_omega
  have sp : d.rsp=caller.rsp-1056 := args.stack.trans guard
  have win := h.window
  have fr := KeptBytes.store m (slot v) (0x404424#64)
  have lo := win.low
  have base := layout.stackBase
  have spN : d.rsp.toNat=caller.rsp.toNat-1056 := by rw [sp]; exact win.at_ (k:=1056) (by decide)
  have dstN : (Fread.dst d).toNat=caller.rsp.toNat-572 := by
    have off : Fread.dst d=caller.rsp-572 := by change word w 7=_; rw [args.dst]; change word v 5+28=_; rw [h.regs.object]; bv_omega
    rw [off]; exact win.at_ (k:=572) (by decide)
  have size : Fread.size d=4 := args.size
  have num : (Fread.size d).toNat=4 := size ▸ rfl
  have out : Outside caller.rsp 32712 56 e.tp 8 := by
    rw [layout.tpEq]; exact ⟨by decide,.inl (Nat.le_trans (by decide : (0x418078:Ptr).toNat+8≤0x419000) base)⟩
  have fsWord : memLoad d.mem e.tp 64=memLoad m e.tp 64 := by
    apply fr.load tls.1.1
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact win.outApart out (x:=(slot v,8)) ⟨1056,by decide,by change 8≤1056+56; decide,guard⟩
  have errno : Musl.errnoSlot d.mem (word d.args 53)=errnoAddr e.tp := by
    unfold Musl.errnoSlot errnoAddr
    rw [fs,fsWord,tls.2.1]
  have thread : Tls d.mem (word d.args 53) d.rsp 2208 1112 := by
    refine ⟨fs ▸ fr.readable tls.1,fs ▸ ⟨out.1,.inl ?_⟩,errno ▸ fr.writable (layout.codeEq ▸ tls.2.2.2),errno ▸ ?_⟩
    · rw [layout.tpEq,spN]; change 0x418078+8≤caller.rsp.toNat-1056-2208; omega
    · rw [layout.tpEq]; exact ⟨by decide,.inl (by rw [spN]; change 0x4180ac+4≤caller.rsp.toNat-1056-2208; omega)⟩
  have gap {p : Ptr} {n : Nat} (foreign : FileHeap.Foreign e.env p n) :
      NumDisjoint (p,n) (Fread.fp d,allocationBytes) := fp ▸ (alloc.apart (p,n) foreign).symm
  have current : RegularRefillState d 1112 .tokenizer e.initial e.streams.tok pages Spec.Llama2c.tokBytes.toList d.mem := by
    refine ⟨kernel,rfl,room.rep,timer,fr.space ▸ file.fresh,⟨0,Nat.zero_le _,file.cursor.kernel.kept fr⟩,thread,?_,?_,?_,rfl,rfl⟩
    · rw [fs]; apply gap; rw [layout.tpEq]; exact ⟨_,layout.dataSeg,by decide,by decide⟩
    · rw [errno,fs,layout.tpEq]; unfold NumDisjoint; decide
    · rw [errno]; apply gap; rw [layout.tpEq]; exact ⟨_,layout.dataSeg,by decide,by decide⟩
  have staticBelow : dataBase+dataLen≤d.rsp.toNat-2208 := by
    rw [spN]; change dataBase+dataLen≤caller.rsp.toNat-1056-2208; unfold dataBase dataLen; omega
  have dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst d,(Fread.size d).toNat) := by
    left; change dataBase+dataLen≤(Fread.dst d).toNat; unfold dataBase dataLen; omega
  have tpDest : NumDisjoint (word d.args 53,8) (Fread.dst d,(Fread.size d).toNat) := by
    left; rw [fs,layout.tpEq]; change 0x418078+8≤(Fread.dst d).toNat; omega
  have whole := fp ▸ fr.writable (layout.codeEq ▸ alloc.write)
  have en := room.entry args.one (size ▸ (by decide))
  have staticFile := gap layout.data
  have nested := (mainNestedWindow (depth:=2208) sp layout (win.of_space fr.space) (by decide)).1
  have slabDest : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.dst d,(Fread.size d).toNat) := by
    left; change 0x416fa0+0x1220≤(Fread.dst d).toNat; omega
  have slabFile := gap (show FileHeap.Foreign e.env 0x416fa0 0x1220 from ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩)
  have fixed : Musl.errnoSlot d.mem (word d.args 53)=0x4180ac := by rw [errno,layout.tpEq]; decide
  have ready := current.regular room whole en ret df (by omega) inode File.frozenOffsetBound staticBelow dataDest tpDest staticFile
      (fp ▸ buffer) (by omega) (by omega)
  exact ⟨ready,File.persistent room nested current whole ready staticBelow dataDest tpDest staticFile slabDest slabFile fixed,
    File.stackReadRoom (c:=d) room current cursor whole en staticBelow dataDest tpDest staticFile (by omega) (by omega),
    kernel,room.rep,cursor⟩

theorem MainHeader.fread {e caller c v m rs H pages w}
    (h : MainHeader e caller c v m rs) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (file : RecordFile e pages H m (word v 0) 0 0) (alloc : OpenAllocation e.env m (word v 0))
    (tls : ErrnoOk e.env m e.tp) (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (buffer : (word v 0).toNat+1264≤AddressSpace.userAddressLimit)
    (args : ReadArgs .header v w m) : Fread.RegularReady (readCtx .header v w m) :=
  (h.freadItem layout file alloc tls inode stack buffer args).ready

end ProvableZdr.Llama2c.BuildTokenizer.Build
