import ProvableZdr.Llama2c.ReadCheckpoint.OpenedBytes
import ProvableZdr.Llama2c.ReadCheckpoint.OpenedSpace
import ProvableZdr.Llama2c.ReadCheckpoint.MagicReturn
import ProvableZdr.Llama2c.ReadCheckpoint.VersionSite

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- Block 2 installs the return word at the same reader stack slot as
block 0. The 2,304-byte foreign window covers every nested refill. -/
theorem AtEntry.firstItem
    {c initial entryTid body s E H tp above phase tid v m rs w}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) (test : RegistersKeptBut [19] v w)
    {pages} (image : FileImage c.mem s.ckpt pages (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen)
    (domain : SingleSpaceId c.mem) (unmapped : UnmappedFile (Memory.space c.mem) s.ckpt) :
    Writable code m (slot w) 8 ∧ ∀ args, Fread1Args w args →
      let d := firstCall w args m
      FirstHeader d (above+96) ∧ CheckpointItem d (above+96) initial s.ckpt pages body 0 := by
  obtain ⟨wr,first⟩ := entry.firstHeader full foreign opened nz test
  refine ⟨wr,?_⟩
  intro args move
  let d := firstCall w args m
  have hdr := first args move
  have alloc := opened.allocation nz
  obtain ⟨bytes,tree,tls⟩ := entry.openedBytes opened nz image
  have win := entry.openedWindow opened nz full foreign
  have slotEq := (opened.stackAfterTest test).2
  have rspD : d.rsp=c.rsp-96 := move.2.2.2.2.2.1.trans slotEq
  have ld : d.rsp.toNat=c.rsp.toNat-96 := rspD ▸ win.at_ (k:=96) (by decide)
  have low := full.low
  have file : Fread.fp d=word v 0 :=
    move.2.2.2.1.trans (congrArg (Value.get 64) (test.get 0 (by decide) (by decide)))
  have fs : word d.args 53=tp := by
    change args[53].get 64=_
    rw [move.2.2.2.2.2.2.get 53 (by decide) (by decide),test.get 53 (by decide) (by decide)]
    have eq := congrArg Prod.fst opened.1.1.2.2.2.2.2.2.2.2
    exact eq.trans (show word (atFopen c).args 53=tp from entry.fs)
  have fr : KeptBytes m d.mem [(slot w,8)] := KeptBytes.store _ _ _
  have write : Writable code d.mem (Fread.fp d) allocationBytes :=
    file ▸ fr.writable (entry.layout.codeEq ▸ alloc.write)
  have tpOut : Outside c.rsp 2304 above tp 8 := by
    rw [entry.layout.tpEq]
    exact ⟨by decide,.inl (Nat.le_trans (by decide : (0x418078 : Ptr).toNat+8≤0x419000) below)⟩
  have errno : Musl.errnoSlot d.mem (word d.args 53)=errnoAddr tp := by
    unfold Musl.errnoSlot errnoAddr
    rw [fs,fr.load tls.1.1 (by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      apply win.outApart tpOut (x:=(slot w,8)) ⟨96,by decide,by dsimp; omega,slotEq⟩),tls.2.1]
  have thread : Tls d.mem (word d.args 53) d.rsp 2208 (above+96) := by
    refine ⟨fs ▸ fr.readable tls.1,fs ▸ ⟨tpOut.1,.inl ?_⟩,errno ▸ fr.writable (entry.layout.codeEq ▸ tls.2.2.2),errno ▸ ?_⟩
    · rw [entry.layout.tpEq,ld]; change 0x418078+8≤c.rsp.toNat-96-2208; omega
    · rw [entry.layout.tpEq]; exact ⟨by decide,.inl (by rw [ld]; change 0x4180ac+4≤c.rsp.toNat-96-2208; omega)⟩
  have dataGap {p : Ptr} {n : Nat} (r : FileHeap.Foreign E p n) :
      NumDisjoint (p,n) (Fread.fp d,allocationBytes) := file ▸ (alloc.apart _ r).symm
  obtain ⟨single,fresh⟩ := AtEntry.openedSpace opened nz domain unmapped
  have kernel : RefillKernel m s.ckpt pages (Spec.Llama2c.ckptBytes body) initial :=
    ⟨alloc.sys,single.onlyCurrent,tree.trans entry.sameFS,bytes⟩
  have start : RefillState d (above+96) initial s.ckpt pages body d.mem := by
    refine ⟨kernel.kept fr (fun _ hx => List.mem_singleton.mp hx ▸ wr),rfl,hdr.room.rep,hdr.timer,
      fr.space ▸ fresh,⟨0,Nat.zero_le _,(entry.openedOffset opened nz).kept fr⟩,thread,?_,?_,?_,rfl,rfl⟩
    · rw [fs]; apply dataGap; rw [entry.layout.tpEq]; exact ⟨_,entry.layout.dataSeg,by decide,by decide⟩
    · rw [errno,fs,entry.layout.tpEq]; unfold NumDisjoint; decide
    · rw [errno]; apply dataGap; rw [entry.layout.tpEq]; exact ⟨_,entry.layout.dataSeg,by decide,by decide⟩
  have off := (entry.openedOffset opened nz).kept fr
  have empty : (Fread.last d-Fread.first d).toNat=0 := by rw [hdr.last,hdr.first,BitVec.sub_self]; rfl
  have cursor : BufferCursor d.mem (Fread.fp d) s.ckpt (Spec.Llama2c.ckptBytes body) 0 := by
    constructor
    · change 0+(Fread.last d-Fread.first d).toNat≤_; rw [empty]; exact Nat.zero_le _
    · change AtOffset d.mem s.ckpt (0+(Fread.last d-Fread.first d).toNat); rw [empty]; exact off
    · intro i hi; change i<(Fread.last d-Fread.first d).toNat at hi; rw [empty] at hi; omega
  have n : (Fread.size d).toNat=4 := hdr.size ▸ rfl
  refine ⟨hdr,hdr.room,start,cursor,write,?_,by omega,?_,hdr.one,hdr.df,hdr.ret,hdr.size ▸ (by decide),
    n ▸ (by decide),?_,entry.files.ckptFile,length,?_,dataGap entry.layout.data,file ▸ alloc.belowTask,?_⟩
  · rw [rspD]; exact fr.writable (win.writeAt (k:=96) (by decide) (by decide))
  · change word args 3=word args 1; exact move.2.2.2.2.1.trans move.2.2.2.1.symm
  · rw [n]; simp only [Spec.Llama2c.ckptBytes,List.length_append]
    exact Nat.le_trans (by decide +kernel : 4≤Spec.Llama2c.header.length) (Nat.le_add_right ..)
  · change dataBase+dataLen≤d.rsp.toNat-2208; rw [ld]; unfold dataBase dataLen; omega
  · change d.rsp.toNat+(above+96)≤_; rw [ld]; omega

theorem AtEntry.firstWord {S : Callees} (plan : Plan S)
    {c initial entryTid body s E H tp above phase tid v m rs w}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) (test : RegistersKeptBut [19] v w)
    {pages} (image : FileImage c.mem s.ckpt pages (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen) (capacity : 4≤plan.limit)
    (domain : SingleSpaceId c.mem) (unmapped : UnmappedFile (Memory.space c.mem) s.ckpt) :
    Writable code m (slot w) 8 ∧ ∀ args, Fread1Args w args →
      Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf
        (FirstWord (OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid)
          (above+96) initial s.ckpt pages body) rs := by
  obtain ⟨wr,prepared⟩ := entry.firstItem full foreign below stack opened nz test image length domain unmapped
  refine ⟨wr,?_⟩
  intro args move
  obtain ⟨hdr,it⟩ := prepared args move
  apply it.call plan hdr.pc (by rw [hdr.size]; exact capacity)
  refine ⟨⟨hdr.size,?_⟩,v,m,w,args,opened,nz,test,move,rfl⟩
  change word args 7=word args 4+28
  rw [move.1,move.2.2.2.2.2.1]; bv_omega

theorem AtEntry.firstReadMagic {S : Callees} (plan : Plan S)
    {c initial entryTid body s E H tp above phase tid v m rs w}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) (test : RegistersKeptBut [19] v w)
    {pages} (image : FileImage c.mem s.ckpt pages (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen) (capacity : 4≤plan.limit)
    (domain : SingleSpaceId c.mem) (unmapped : UnmappedFile (Memory.space c.mem) s.ckpt) :
    Writable code m (slot w) 8 ∧ ∀ args, Fread1Args w args →
      Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf
        (MagicReadResult (OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid)) rs := by
  obtain ⟨wr,prepared⟩ := entry.firstItem full foreign below stack opened nz test image length domain unmapped
  refine ⟨wr,?_⟩
  intro args move
  obtain ⟨hdr,it⟩ := prepared args move
  have off := it.cursor.offset
  change AtOffset _ _ (0+(Fread.last _-Fread.first _).toNat) at off
  rw [hdr.last,hdr.first,BitVec.sub_self] at off
  apply hdr.magicCall plan move it.state it.whole it.below it.statics off
  exact hdr.callsFromState plan capacity opened nz test move it.state it.whole it.regular it.length
    it.below it.statics it.buffer it.stack

/-- The plain fread continuation obtained by projecting the checked return state. -/
theorem AtEntry.firstRead {S : Callees} (plan : Plan S)
    {c initial entryTid body s E H tp above phase tid v m rs w}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (below : 0x419000≤c.rsp.toNat-2304)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit)
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) (test : RegistersKeptBut [19] v w)
    {pages} (image : FileImage c.mem s.ckpt pages (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen) (capacity : 4≤plan.limit)
    (domain : SingleSpaceId c.mem) (unmapped : UnmappedFile (Memory.space c.mem) s.ckpt) :
    Writable code m (slot w) 8 ∧ ∀ args, Fread1Args w args →
      Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf
        (FirstReadResult (OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid)) rs := by
  obtain ⟨wr,call⟩ := entry.firstReadMagic plan full foreign below stack opened nz test image length capacity domain unmapped
  refine ⟨wr,?_⟩
  intro args move
  obtain ⟨ctx,ok⟩ := call args move
  refine ⟨ctx,ok.size,ok.pre,?_,ok.exit,ok.fault,ok.faultMap⟩
  intro output suffix post
  obtain ⟨pc,traced,_⟩ := ok.post output suffix post
  exact ⟨pc,traced⟩

end ProvableZdr.Llama2c.ReadCheckpoint
