import ProvableZdr.Llama2c.ReadCheckpoint.NextItem
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNextCursor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- Observations at an actual header fread entry. The logical position counts
consumed bytes. The physical fd offset includes any unread FILE buffer. -/
structure TimerItem (c : Call) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) (pos : Nat) : Prop where
  room : HeaderRoom c above
  state : RefillState c above initial inode pages body c.mem true
  cursor : BufferCursor c.mem (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos
  whole : Writable code c.mem (Fread.fp c) allocationBytes
  locals : Writable code c.mem c.rsp 96
  localsFit : 96≤above
  rbx : word c.args 3=Fread.fp c
  items : word c.args 2=1
  df : c.args[22].get 1=0
  ret : c.Returnable
  positive : Fread.size c≠0
  small : (Fread.size c).toNat≤28
  fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length
  regular : RegularTmpfs initial.external.fileSystem inode
  length : body.length=Spec.Llama2c.bodyLen
  below : dataBase+dataLen≤c.rsp.toNat-2208
  statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)
  buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit
  stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit

namespace TimerItem

theorem ready {c above initial inode pages body pos} (it : TimerItem c above initial inode pages body pos) :
    Fread.Timer.RegularReady c :=
  it.state.timerRegular it.room it.whole (it.room.entry it.items it.positive) it.ret it.df it.small it.regular it.length
    it.below it.statics it.buffer it.stack

theorem returnedState {c above initial inode pages body pos o rs} (it : TimerItem c above initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) : RefillState c above initial inode pages body o.store true := by
  obtain ⟨nominal,_,result,_,times,_⟩ := post
  apply RefillState.expired _ times
  have past {n m log} (history : Fread.Timer.History c n m log) :=
    it.state.timerHistory it.room it.whole it.ready.entry it.below it.statics history
  cases result with
  | full hist _ => exact (past hist).2
  | sticky hist _ stopped _ =>
    obtain ⟨_,oriented,_,store⟩ := stopped
    rw [store]; exact (past hist).2.afterMode it.room oriented
  | stopped hist _ step _ store _ =>
    rw [store]; exact ((past hist).2.afterTimerStep it.room it.whole step (past hist).1).2

theorem returnedABI {c o rs} (post : Fread.Timer.regularSpec.post c o rs) :
    c.Returns o ∧ o.values[22].get 1=0 := by
  obtain ⟨nominal,abi,_,df,_,same⟩ := post
  rw [same]
  exact ⟨abi,df⟩

end TimerItem

theorem TimerItem.returnSlot {c above initial inode pages body pos o rs w}
    (it : TimerItem c above initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) (regs : HeaderRegs o.values w) :
    slot w=c.rsp ∧ Writable code o.store (slot w) 8 := by
  obtain ⟨abi,df⟩ := returnedABI post
  have slotEq : slot w=c.rsp := by unfold slot; rw [regs.rsp,abi.2.1]; bv_omega
  have locals := Musl.Stdio.Exit.writableOfSpace (it.returnedState post).view it.locals
  exact ⟨slotEq,slotEq ▸ locals.sub (Nat.le_refl _) (by omega)⟩

theorem TimerItem.next {c above initial inode pages body pos o rs w args dst sz pc}
    (it : TimerItem c above initial inode pages body pos)
    (post : Fread.Timer.regularSpec.post c o rs) (ok : word o.values 0=1) (regs : HeaderRegs o.values w)
    (move : FreadArgs dst sz w args) (pcLow : pc.toNat<Memory.userLimit)
    (nz : sz≠0) (small : sz.toNat≤28)
    (fits : pos+(Fread.size c).toNat+sz.toNat≤(Spec.Llama2c.ckptBytes body).length)
    (lo : c.rsp.toNat+8≤dst.toNat) (hi : dst.toNat+sz.toNat≤c.rsp.toNat+above)
    (write : Writable code c.mem dst sz.toNat) :
    let d := laterCall pc w args o.store
    d.ret=pc ∧ TimerItem d above initial inode pages body (pos+(Fread.size c).toNat) := by
  obtain ⟨abi,df⟩ := returnedABI post
  let d := laterCall pc w args o.store
  have live := it.returnedState post
  obtain ⟨slotEq,wr⟩ := it.returnSlot post regs
  have rsp : d.rsp=c.rsp := move.2.2.2.2.1.trans slotEq
  have file : Fread.fp d=Fread.fp c := move.2.2.2.1.trans (regs.file.trans (abi.2.2.1.trans it.rbx))
  have fs : word d.args 53=word c.args 53 :=
    (congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.2.get 53 (by decide) (by decide))).trans
      (regs.fs.trans (congrArg Prod.fst abi.2.2.2.2.2.2.2.2))
  have push : d.mem=memStore o.store c.rsp pc := congrArg (fun p => memStore o.store p pc) slotEq
  have fr : KeptBytes o.store d.mem [(slot w,8)] := KeptBytes.store ..
  have view := fr.space.trans live.view
  have wrEntry := it.locals.sub (Nat.le_refl _) (by omega : c.rsp.toNat+8≤c.rsp.toNat+96)
  obtain ⟨ready,after⟩ := it.state.nextHeader (d:=d) it.room it.whole it.ready.entry it.below it.statics
    it.fits it.cursor post ok wrEntry push file rsp fs
  have dest : Fread.dst d=dst := move.1
  have size : Fread.size d=sz := move.2.1
  have room : HeaderRoom d above := by
    refine ⟨rsp ▸ it.room.window.of_space view,it.room.top,ready.file,file ▸ Musl.Stdio.Exit.readableOfSpace view it.room.allocated,?_,?_,?_,?_⟩
    · rw [file,rsp]; exact it.room.offStack
    · rwa [dest,rsp]
    · rwa [dest,rsp,size]
    · rw [dest,size]; exact Musl.Stdio.Exit.writableOfSpace view write
  have ret : d.ret=pc := by
    change memLoad (memStore o.store (slot w) pc) d.rsp 64=pc
    rw [show d.rsp=slot w from move.2.2.2.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  refine ⟨ret,room,ready,?_,file ▸ Musl.Stdio.Exit.writableOfSpace view it.whole,
    rsp ▸ Musl.Stdio.Exit.writableOfSpace view it.locals,it.localsFit,?_,move.2.2.1,?_,⟨?_,show d.ret.toNat<Memory.userLimit from by rw [ret]; exact pcLow⟩,
    size ▸ nz,size ▸ small,size ▸ fits,it.regular,it.length,rsp ▸ it.below,file ▸ it.statics,file ▸ it.buffer,rsp ▸ it.stack⟩
  · change BufferCursor d.mem (Fread.fp d) _ _ _
    exact after
  · change word args 3=_
    rw [show word args 3=word w 3 from congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.2.get 3 (by decide) (by decide)),←move.2.2.2.1]
  · change args[22].get 1=0; rw [move.df,regs.df]; exact df
  · rw [rsp]; exact (Musl.Stdio.Exit.readableOfSpace view it.ret.1)

end ProvableZdr.Llama2c.ReadCheckpoint
