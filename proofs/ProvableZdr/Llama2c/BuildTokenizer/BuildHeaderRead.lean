import ProvableZdr.Llama2c.BuildTokenizer.BuildMainOpenFile
import ProvableZdr.Llama2c.BuildTokenizer.BuildReadWindow
import ProvableZdr.Llama2c.ReadCheckpoint.RegularFileRoom

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout OpenAllocation RefillKernel RegularFileRoom)

/-- The four-byte header read uses the stack field at RBP+28. The guard
    lies below it, and the FILE and its buffer are outside the main stack. -/
theorem MainHeader.readRoomCursor {e caller c v m rs H pages w}
    (h : MainHeader e caller c v m rs) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (file : RecordFile e pages H m (word v 0) 0 0) (allocated : OpenAllocation e.env m (word v 0))
    (args : ReadArgs .header v w m) : let d := readCtx .header v w m
    RegularFileRoom d 1112 .tokenizer ∧ RefillKernel d.mem e.streams.tok pages Spec.Llama2c.tokBytes.toList e.initial ∧
    d.Returnable ∧ d.args[22].get 1=0 ∧ NoArmedTimer d.mem ∧
    File.Cursor d.mem (Fread.fp d) e.streams.tok Spec.Llama2c.tokBytes.toList 0 0 := by
  let d := readCtx .header v w m
  let f := word v 0
  have win := h.window
  have fr := KeptBytes.store m (slot v) (0x404424#64)
  have dst : Fread.dst d=caller.rsp-572 := by
    change word w 7=_; rw [args.dst]; change word v 5+28=_; rw [h.regs.object]; bv_omega
  have size : Fread.size d=4 := args.size
  have fp : Fread.fp d=f := args.file
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [h.regs.stack]; bv_omega
  have sp : d.rsp=caller.rsp-1056 := args.stack.trans guard
  have start : Window d.mem caller.rsp 32712 56 := win.of_space fr.space
  obtain ⟨geo,child⟩ := mainNestedWindow (d:=d) sp layout start (by decide : 1056+2208≤32712)
  have low := win.low
  have spNat : d.rsp.toNat=caller.rsp.toNat-1056 := by rw [sp]; exact win.at_ (k:=1056) (by decide)
  have dstNat : (Fread.dst d).toNat=caller.rsp.toNat-572 := by rw [dst]; exact win.at_ (k:=572) (by decide)
  have wr : Writable Img.code m (slot v) 8 := guard ▸ win.writeAt (k:=1056) (by decide) (by decide)
  have tag : d.ret=0x404424 := by
    change memLoad (memStore m (slot v) (0x404424#64)) (word w 4) 64=_
    rw [args.stack]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have ret : d.Returnable := ⟨sp ▸ start.readAt (k:=1056) (by decide) (by decide),tag ▸ (by decide)⟩
  have guardSpan := HeapHere.within win (show InWindow caller.rsp 32712 56 (slot v,8) from
    ⟨1056,by decide,by change 8≤1056+56; decide,guard⟩)
  have away := allocated.apart (windowRange caller.rsp 32712 56) layout.stackForeign
  obtain ⟨_,_,rep,_⟩ := file.streams.heapFiles ⟨f,.tokenizer⟩ List.mem_cons_self
  have words (off bits : Nat) (member : (off,bits)∈repWords) :
      field d.mem f off bits=field m f off bits := by
    obtain ⟨pos,fit⟩ := repWordsFit _ member
    have bound : f.toNat+allocationBytes≤Memory.userLimit := allocated.read.1
    have lim : off+bits/8≤allocationBytes := Nat.le_trans fit (by decide)
    have addr : (f+BitVec.ofNat 64 off).toNat=f.toNat+off :=
      toNat_add_ofNat bound (by omega : off<allocationBytes)
    have part : Within (f+BitVec.ofNat 64 off,bits/8) (f,allocationBytes) := by
      change f.toNat≤_ ∧ (f+BitVec.ofNat 64 off).toNat+bits/8≤f.toNat+allocationBytes; rw [addr]; omega
    apply fr.load (by change (f+BitVec.ofNat 64 off).toNat+bits/8≤_; rw [addr]; omega)
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact win.injective.apart (by rw [addr]; omega) wr.1 (NumDisjoint.within part guardSpan away)
  have fileAt : FileRep d.mem f .tokenizer := rep.words (fr.readable rep.readable) (fr.writable rep.writable)
    (fr.readable rep.bufRead) (fr.writable rep.bufWrite) words
  have put : Writable Img.code d.mem (Fread.dst d) (Fread.size d).toNat := by
    rw [dst,size]; exact fr.writable (win.writeAt (k:=572) (by decide) (by decide))
  have room := RegularFileRoom.ofStack child (by decide) (.inr rfl) (fp ▸ fileAt) (fp ▸ fr.readable allocated.read)
    (fp ▸ allocated.apart (windowRange d.rsp 2208 1112) geo.stackForeign) (by omega) (by rw [size]; change _+4≤_; omega) put
  have kernel := (file.refill allocated.sys).kept fr (fun _ hx => List.mem_singleton.mp hx ▸ wr)
  obtain ⟨_,eq⟩ := fr.eq
  refine ⟨room,kernel,ret,(congrArg (Value.get 1) args.df).trans h.regs.df,?_,?_⟩
  · change NoArmedTimer (memStore m (slot v) (0x404424#64))
    rw [eq]; exact file.timer
  · rw [fp]
    exact ⟨file.cursor.kernel.kept fr,file.cursor.limit,file.cursor.cap,
      (words 8 64 (by decide)) ▸ file.cursor.low,by rw [words 8 64 (by decide),words 16 64 (by decide)]; exact file.cursor.range,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

theorem MainHeader.readRoom {e caller c v m rs H pages w}
    (h : MainHeader e caller c v m rs) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (file : RecordFile e pages H m (word v 0) 0 0) (allocated : OpenAllocation e.env m (word v 0))
    (args : ReadArgs .header v w m) : let d := readCtx .header v w m
    RegularFileRoom d 1112 .tokenizer ∧ RefillKernel d.mem e.streams.tok pages Spec.Llama2c.tokBytes.toList e.initial ∧
    d.Returnable ∧ d.args[22].get 1=0 ∧ NoArmedTimer d.mem := by
  obtain ⟨room,kernel,ret,df,timer,_⟩ := h.readRoomCursor layout file allocated args
  exact ⟨room,kernel,ret,df,timer⟩

/-- The remaining fread premise is its refill iteration. Entry, layout,
    returnability, DF and timer state follow from the reached fopen state. -/
theorem MainHeader.regular {e caller c v m rs H pages w}
    (h : MainHeader e caller c v m rs) (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (file : RecordFile e pages H m (word v 0) 0 0) (allocated : OpenAllocation e.env m (word v 0))
    (args : ReadArgs .header v w m)
    (refill : let d := readCtx .header v w m
      ∀ n k log, Fread.History d n k log → n.toNat<(Fread.size d).toNat → Fread.RefillRoom d n k) :
    Fread.RegularReady (readCtx .header v w m) := by
  obtain ⟨room,_,ret,df,timer⟩ := h.readRoom layout file allocated args
  exact ⟨room.entry args.one (show Fread.size (readCtx .header v w m)≠0 from (show Fread.size (readCtx .header v w m)=4 from args.size) ▸ (by decide)),ret,room.layout,df,timer,refill⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
