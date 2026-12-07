import ProvableZdr.Llama2c.ReadCheckpoint.ItemResult
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- Recover the seek description from the exact current fd, inode metadata and file length. -/
theorem AtOffset.describeSeek {m id pos size md pages} (off : AtOffset m id pos)
    (found : m.fileSystem.metadata.get? id = some md) (reg : md.kind = .regular)
    (tmp : md.fileSystemType = some .tmpfs) (maximum : md.maxBytes = .known (.exact Spec.Llama2c.maxLfsFileSize))
    (contents : m.fileSystem.contents.get? id = some (.known size pages))
    (low : pos ≤ size) (bound : size ≤ Spec.Llama2c.maxLfsFileSize) :
    ∃ d : Seek.Description m, d.file.file = id ∧ d.file.openFile.offset = pos ∧ d.size = size := by
  obtain ⟨table,entry,selected,slot,opened⟩ := off
  let descr : OpenFile := {OpenLookup.releaseFile id with offset:=pos}
  let ctx : FileContext m table := ⟨⟨3,entry,descr,slot,opened⟩,id,md,rfl,found⟩
  refine ⟨⟨table,selected,ctx,rfl,?_,reg,tmp,maximum,size,?_,bound,Nat.le_trans low bound⟩,rfl,rfl,rfl⟩
  · change (((0x8000 : BitVec 32) &&& OpenFlags.O_PATH) != 0)=false; decide
  · rw [show ctx.file = id from rfl,contents]; rfl

abbrev groupWord (v : Regs) (m : KernelData) := memStore m (0x417324 : Ptr) (memLoad m (word v 4+28) 32)
abbrev seekCall (w args : Regs) (m : KernelData) : Call :=
  ⟨args,memStore (groupWord w m) (slot w) (0x40206f : Ptr)⟩

theorem seekFrame (w args : Regs) (m : KernelData) :
    KeptBytes m (seekCall w args m).mem [((0x417324 : Ptr),4),(slot w,8)] :=
  (KeptBytes.store m (0x417324 : Ptr) (memLoad m (word w 4+28) 32)).trans (KeptBytes.store ..)

/-- The actual GS store and call push preserve the checkpoint FILE and
leave all fflush stack slots apart from its header. -/
theorem seekGeometry {c : Call} {above o w args} (room : HeaderRoom c above)
    (rbx : word c.args 3 = Fread.fp c) (ret : c.Returnable)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (abi : c.Returns o) (regs : HeaderRegs o.values w) (move : FseekArgs w args)
    (oldView : Memory.space o.store = Memory.space c.mem)
    (file : FileRep o.store (Fread.fp c) .checkpoint)
    (slotEq : slot w = c.rsp) (wr : Writable code o.store (slot w) 8) :
    let d := seekCall w args o.store
    Fflush.Entry d ∧ FileRep d.mem (Fseek.fp d) .checkpoint ∧ d.Returnable ∧ d.ret=0x40206f := by
  let d := seekCall w args o.store
  have fr := seekFrame w args o.store
  have rsp : d.rsp=c.rsp := move.2.2.2.1.trans slotEq
  have ptr : Fseek.fp d=Fread.fp c := move.1.trans (regs.file.trans (abi.2.2.1.trans rbx))
  have view := fr.space.trans oldView
  have win := room.window.of_space oldView
  have slotIn : InWindow c.rsp 2208 above (slot w,8) := ⟨0,by decide,by dsimp; have := room.top; omega,by simpa using slotEq⟩
  have gap : NumDisjoint (Fread.fp c,allocationBytes) (0x417324,4) :=
    NumDisjoint.within (show Within (Fread.fp c,allocationBytes) (Fread.fp c,allocationBytes) from ⟨Nat.le_refl _,Nat.le_refl _⟩)
      (show Within (0x417324,4) (BitVec.ofNat 64 dataBase,dataLen) from by unfold Within; decide) statics.symm
  have lim := room.allocated.1
  change (Fread.fp c).toNat+1264≤Memory.userLimit at lim
  have rep : FileRep d.mem (Fseek.fp d) .checkpoint := by
    rw [ptr]; apply file.ofFields fr.space
    intro off bits fit
    change off+bits/8≤232 at fit
    have addr := toNat_add_ofNat room.allocated.1 (i:=off) (by change off<1264; omega)
    have sub : Within (Fread.fp c+BitVec.ofNat 64 off,bits/8) (Fread.fp c,allocationBytes) := by
      change (Fread.fp c).toNat≤(Fread.fp c+BitVec.ofNat 64 off).toNat ∧ (Fread.fp c+BitVec.ofNat 64 off).toNat+bits/8≤(Fread.fp c).toNat+1264
      rw [addr]; omega
    apply fr.load_disj win.injective (by rw [addr]; omega)
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨by decide,NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ gap⟩
    · exact ⟨wr.1,NumDisjoint.within sub (HeapHere.within win slotIn) room.offStack⟩
  have here := room.window.of_space view
  have en : Fflush.Entry d := by
    refine ⟨fileAccessOf rep here.injective,rep.nonnull,rep.lock,here.room d rsp rfl (by decide) room.top,?_⟩
    intro i
    have addr : StackWords.slot d i=c.rsp-BitVec.ofNat 64 (8*i.val) := by unfold StackWords.slot; rw [rsp]
    have fit : 8≤8*i.val+above := by have := room.top; omega
    have low : 8*i.val≤2208 := by have := i.isLt; omega
    have inside := HeapHere.within here (show InWindow c.rsp 2208 above (StackWords.slot d i,8) from ⟨_,low,fit,addr⟩)
    apply here.injective.apart (addr ▸ (here.readAt low fit).1) rep.readable.1
    change NumDisjoint _ (Fseek.fp d,Musl.Stdio.fileBytes)
    rw [ptr]; exact NumDisjoint.within inside (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩) room.offStack.symm
  have target : d.ret=0x40206f := by
    change memLoad (memStore (groupWord w o.store) (slot w) _) d.rsp 64=_
    rw [show d.rsp=slot w from move.2.2.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((KeptBytes.store ..).writable wr)
  exact ⟨en,rep,⟨rsp ▸ Musl.Stdio.Exit.readableOfSpace view ret.1,by rw [target]; decide⟩,target⟩

end ProvableZdr.Llama2c.ReadCheckpoint
