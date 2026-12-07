import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordFile
import ProvableZdr.Llama2c.BuildTokenizer.FilePersistent

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Llama2c.Calls Mallocng
open Llama2c.ReadCheckpoint (RegularFileRoom RegularRefillState StdioLayout)

/-- Descriptor, FILE, TLS, and heap state shared by the mapped and null
    destinations before fread inspects its buffered prefix. -/
theorem RecordFile.refillState {e pages H c pos left above}
    (file : RecordFile e pages H c.mem (Fread.fp c) pos left)
    (layout : StdioLayout e.env e.tp c.rsp 2208 above)
    (inv : HeapInv e.env c.mem H) (sys : HeapSys c.mem) (tls : ErrnoOk e.env c.mem e.tp)
    (fs : word c.args 53=e.tp) :
    RegularRefillState c above .tokenizer e.initial e.streams.tok pages Spec.Llama2c.tokBytes.toList c.mem := by
  obtain ⟨_,own,rep,_⟩ := file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self
  have err : Musl.errnoSlot c.mem (word c.args 53)=errnoAddr e.tp := by
    unfold Musl.errnoSlot errnoAddr; rw [fs,tls.2.1]
  have tpIn : Within (e.tp,8) ((0x416fa0:Ptr),0x1220) := by rw [layout.tpEq]; unfold Within; decide
  have errnoIn : Within (errnoAddr e.tp,4) ((0x416fa0:Ptr),0x1220) := by rw [layout.tpEq]; unfold Within; decide
  have self (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have foreign : FileHeap.Foreign e.env 0x416fa0 0x1220 := ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩
  have apart := (alloc_foreign inv own foreign).symm
  have thread : Tls c.mem (word c.args 53) c.rsp 2208 above := by
    refine ⟨fs ▸ tls.1,fs ▸ ?_,err ▸ (layout.codeEq ▸ tls.2.2.2),err ▸ layout.errnoOut⟩
    rw [layout.tpEq]
    exact ⟨by decide,.inl (Nat.le_trans (by decide : (0x418078:Ptr).toNat+8≤0x419000) layout.stackBase)⟩
  refine ⟨file.refill sys,rfl,rep,file.timer,file.fresh,⟨pos+left,file.cursor.limit,file.cursor.kernel⟩,thread,
      fs ▸ NumDisjoint.within tpIn (self _) apart,?_,err ▸ NumDisjoint.within errnoIn (self _) apart,rfl,rfl⟩
  rw [err,fs,layout.tpEq]; unfold NumDisjoint; decide

/-- Admit the next item from the actual partially buffered tokenizer FILE.
    The destination may lie anywhere in another live allocation or in the
    caller's frame. Its logical offset need not equal the kernel offset. -/
theorem RecordFile.item {e pages H c pos left above}
    (file : RecordFile e pages H c.mem (Fread.fp c) pos left)
    (layout : StdioLayout e.env e.tp c.rsp 2208 above) (room : RegularFileRoom c above .tokenizer)
    (inv : HeapInv e.env c.mem H) (sys : HeapSys c.mem) (tls : ErrnoOk e.env c.mem e.tp)
    (inode : Spec.Llama2c.FileIs e.initial e.streams.tok Spec.Llama2c.tokBytes.toList)
    (fs : word c.args 53=e.tp) (en : Fread.Entry c) (ret : c.Returnable) (df : c.args[22].get 1=0)
    (small : (Fread.size c).toNat≤28)
    (destData : NumDisjoint ((0x416fa0:Ptr),0x1220) (Fread.dst c,(Fread.size c).toNat))
    (fileMax : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (destMax : (Fread.dst c).toNat+(Fread.size c).toNat≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) :
    File.Item c e.streams.tok pos left pages Spec.Llama2c.tokBytes.toList e.initial := by
  obtain ⟨_,own,rep,_⟩ := file.streams.heapFiles ⟨Fread.fp c,.tokenizer⟩ List.mem_cons_self
  have err : Musl.errnoSlot c.mem (word c.args 53)=errnoAddr e.tp := by
    unfold Musl.errnoSlot errnoAddr; rw [fs,tls.2.1]
  have tpIn : Within (e.tp,8) ((0x416fa0:Ptr),0x1220) := by rw [layout.tpEq]; unfold Within; decide
  have errnoIn : Within (errnoAddr e.tp,4) ((0x416fa0:Ptr),0x1220) := by rw [layout.tpEq]; unfold Within; decide
  have dataIn : Within ((BitVec.ofNat 64 dataBase),dataLen) ((0x416fa0:Ptr),0x1220) := by unfold Within; decide
  have self (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have foreign : FileHeap.Foreign e.env 0x416fa0 0x1220 := ⟨_,layout.dataSeg,Nat.le_refl _,Nat.le_refl _⟩
  have apart := (alloc_foreign inv own foreign).symm
  have start := file.refillState layout inv sys tls fs
  have below : dataBase+dataLen≤c.rsp.toNat-2208 := Nat.le_trans (by decide : dataBase+dataLen≤0x419000) layout.stackBase
  have dataDest := NumDisjoint.within dataIn (self _) destData
  have tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat) := fs ▸ NumDisjoint.within tpIn (self _) destData
  have dataFile := NumDisjoint.within dataIn (self _) apart
  have whole : Writable Img.code c.mem (Fread.fp c) allocationBytes := layout.codeEq ▸ (FileHeap.allocationAccess inv own).2
  have ready := start.regular room whole en ret df small inode File.frozenOffsetBound below dataDest tpDest dataFile fileMax destMax stack
  have fixed : Musl.errnoSlot c.mem (word c.args 53)=0x4180ac := by rw [err,layout.tpEq]; decide
  exact ⟨ready,File.persistent room layout start whole ready below dataDest tpDest dataFile destData apart fixed,
    File.heapReadRoom room start file.cursor whole ready below dataDest tpDest dataFile
    (err ▸ (NumDisjoint.within errnoIn (self _) destData).symm),file.refill sys,rep,file.cursor⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
