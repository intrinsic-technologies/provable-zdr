import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordReturn
import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordGuard

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls
open Llama2c.ReadCheckpoint (StdioLayout RegularFileRoom)

set_option maxRecDepth 6000

/-- The score destination is a four-byte cell in the tokenizer's live table.
    The next length uses the local word at RSP+12. Both are admitted from
    the record registers, allocator and FILE before the guard push. -/
theorem RecordRegs.enteredField {e pages H caller i keep v m w fp pos left f}
    (r : RecordRegs caller i fp e.tp v) (inside : i<32000) (which : f=.score ∨ f=.length)
    (file : RecordFile e pages H m fp pos left) (heap : HeapHere e.env H e.tp keep m caller.rsp 32712 56)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (score : f=.score → (memLoad m (word v 5+8) 64,128000)∈H.allocs)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (limits : ∀ x∈H.allocs,x.1.toNat+x.2≤AddressSpace.userAddressLimit)
    (issued : ReadArgs f v w m) :
    EnteredItem e pages H caller (readCtx f v w m) keep pos left := by
  let d := readCtx f v w m
  have store : f.store v m=m := by rcases which with rfl|rfl <;> rfl
  have kind : f≠.header := by rcases which with rfl|rfl <;> intro e <;> cases e
  obtain ⟨here,observed,geo,win,ret,fs,df,sp⟩ := r.enterRead kind (store ▸ file) (store ▸ heap) layout issued
  have guard : GuardedRead e pages H caller d keep pos left := ⟨here,observed,geo,win,ret,fs,df,sp⟩
  have spN : d.rsp.toNat=caller.rsp.toNat-1056 := by rw [sp]; exact heap.window.at_ (k:=1056) (by decide)
  have size : Fread.size d=4 := issued.size.trans (by rcases which with rfl|rfl <;> rfl)
  have num : (Fread.size d).toNat=4 := size ▸ rfl
  have stream := observed.streams.heapFiles ⟨Fread.fp d,.tokenizer⟩ List.mem_cons_self
  have own := stream.2.1
  have low := heap.window.low
  have data : FileHeap.Foreign e.env 0x416fa0 0x1220 := ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩
  have facts : RegularFileRoom d 1112 .tokenizer ∧
      NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.dst d,(Fread.size d).toNat) ∧
      (Fread.dst d).toNat+(Fread.size d).toNat≤AddressSpace.userAddressLimit ∧
      HeapSafe H e.tp (Fread.dst d,(Fread.size d).toNat) := by
    rcases which with sc|len
    · subst f
      let base := memLoad m (word v 5+8) 64
      have table : (base,128000)∈H.allocs := score rfl
      have cell : Fread.dst d=base+BitVec.ofNat 64 (4*i) := by
        change word w 7=_; rw [issued.dst]; change base+word v 3=_; rw [r.offset]
      have rd := (FileHeap.allocationAccess here.inv table).1
      have addr : (Fread.dst d).toNat=base.toNat+4*i :=
        cell ▸ toNat_add_ofNat rd.1 (by omega : 4*i<128000)
      have sub : Within (Fread.dst d,(Fread.size d).toNat) (base,128000) := by
        change base.toNat≤(Fread.dst d).toNat ∧ (Fread.dst d).toNat+(Fread.size d).toNat≤base.toNat+128000; omega
      have gap := apartMembers (Calloc.allocs_disjoint here.inv) table own (fun eq =>
        (by decide : (128000:Nat)≠allocationBytes) (congrArg Prod.snd eq))
      have distinct : base≠Fread.fp d := by
        change base.toNat+128000≤(Fread.fp d).toNat ∨ (Fread.fp d).toNat+1264≤base.toNat at gap
        intro eq; rw [eq] at gap; omega
      have cap : base.toNat+128000≤AddressSpace.userAddressLimit := limits _ table
      exact ⟨RegularFileRoom.ofAllocation win (by decide) geo here.inv (.inr rfl) stream.2.2.1 own table distinct sub,
        NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (alloc_foreign here.inv table data).symm,by omega,guard.safeAllocation table sub⟩
    · subst f
      have dst : Fread.dst d=caller.rsp-1036 := issued.dst.trans r.lengthAddr
      have addr : (Fread.dst d).toNat=caller.rsp.toNat-1036 := by rw [dst]; exact heap.window.at_ (k:=1036) (by decide)
      have put : Writable Img.code d.mem (Fread.dst d) (Fread.size d).toNat := by
        rw [dst,num]; exact here.window.writeAt (k:=1036) (by decide) (by decide)
      refine ⟨RegularFileRoom.ofStack win (by decide) (.inr rfl) stream.2.2.1
        (FileHeap.allocationAccess here.inv own).1 (alloc_foreign here.inv own geo.stackForeign)
        (by omega) (by omega) put,?_,by omega,?_⟩
      · left; change 0x416fa0+0x1220≤(Fread.dst d).toNat
        have base := layout.stackBase; omega
      · apply here.windowSafe
        exact ⟨1036,by decide,by rw [num]; change 4≤1036+56; decide,dst⟩
  obtain ⟨room,sep,dstMax,safe⟩ := facts
  refine ⟨guard,room,safe,?_⟩
  exact observed.item (c:=d) geo room here.inv here.sys here.errno inode fs (room.entry issued.one (size ▸ (by decide)))
    ret df (by omega) sep (limits _ own) dstMax (by omega)

theorem RecordRegs.fieldItem {e pages H caller i keep v m w fp pos left f}
    (r : RecordRegs caller i fp e.tp v) (inside : i<32000) (which : f=.score ∨ f=.length)
    (file : RecordFile e pages H m fp pos left) (heap : HeapHere e.env H e.tp keep m caller.rsp 32712 56)
    (layout : StdioLayout e.env e.tp caller.rsp 32712 56)
    (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (score : f=.score → (memLoad m (word v 5+8) 64,128000)∈H.allocs)
    (stack : caller.rsp.toNat+56≤AddressSpace.userAddressLimit)
    (limits : ∀ x∈H.allocs,x.1.toNat+x.2≤AddressSpace.userAddressLimit)
    (issued : ReadArgs f v w m) :
    File.Item (readCtx f v w m) e.streams.tok pos left pages Spec.Llama2c.tokBytes.toList e.initial :=
  (r.enteredField inside which file heap layout inode score stack limits issued).item

end ProvableZdr.Llama2c.BuildTokenizer.Build
