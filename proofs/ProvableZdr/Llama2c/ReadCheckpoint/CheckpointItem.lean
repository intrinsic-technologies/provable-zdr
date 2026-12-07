import ProvableZdr.Llama2c.ReadCheckpoint.HeaderPush

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- Observations at an actual header fread entry. The logical position counts
consumed bytes. The physical fd offset includes any unread FILE buffer. -/
structure CheckpointItem (c : Call) (above : Nat) (initial : KernelState) (inode : FileId)
    (pages : ReadFileVector.Pages) (body : List UInt8) (pos : Nat) : Prop where
  room : HeaderRoom c above
  state : RefillState c above initial inode pages body c.mem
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
  regular : Spec.Llama2c.FileIs initial inode (Spec.Llama2c.ckptBytes body)
  length : body.length=Spec.Llama2c.bodyLen
  below : dataBase+dataLen≤c.rsp.toNat-2208
  statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes)
  buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit
  stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit

namespace CheckpointItem

theorem ready {c above initial inode pages body pos} (it : CheckpointItem c above initial inode pages body pos) :
    Fread.RegularReady c :=
  it.state.regular it.room it.whole (it.room.entry it.items it.positive) it.ret it.df it.small it.regular it.length
    it.below it.statics it.buffer it.stack

/-- Every accepted fread return keeps the physical file, address space,
    kernel resources, timer and TLS facts, including EOF and error. -/
theorem returnedState {c above initial inode pages body pos o rs} (it : CheckpointItem c above initial inode pages body pos)
    (post : Fread.regularSpec.post c o rs) : RefillState c above initial inode pages body o.store := by
  have past {n m log} (history : Fread.History c n m log) :=
    it.state.history it.room it.whole it.ready.entry it.below it.statics history
  cases post.2.1 with
  | full hist _ => exact (past hist).2
  | sticky hist _ stopped _ =>
    obtain ⟨_,oriented,_,store⟩ := stopped
    rw [store]; exact (past hist).2.afterMode it.room oriented
  | stopped hist _ step _ store _ =>
    rw [store]; exact ((past hist).2.afterStep it.room it.whole step (past hist).1).2

theorem completed {c above initial inode pages body pos o rs} (it : CheckpointItem c above initial inode pages body pos)
    (post : Fread.regularSpec.post c o rs) (one : word o.values 0=1) :
    RefillState c above initial inode pages body o.store ∧
    BufferCursor o.store (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) (pos+(Fread.size c).toNat) := by
  have hist : Fread.History c (Fread.size c) o.store rs := by
    cases post.2.1 with
    | full past _ => exact past
    | sticky _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
    | stopped _ _ _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
  have en := it.room.entry it.items it.positive
  exact ⟨(it.state.history it.room it.whole en it.below it.statics hist).2,
    it.state.completedCursor it.room it.whole en it.below it.statics it.fits it.cursor hist rfl⟩

end CheckpointItem

end ProvableZdr.Llama2c.ReadCheckpoint
