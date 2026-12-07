import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItem

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The reader's item-count and content checks preserve the live FILE
register, stack pointer, thread pointer and direction flag. -/
structure HeaderRegs (v w : Regs) : Prop where
  file : word w 3=word v 3
  rsp : word w 4=word v 4
  fs : word w 53=word v 53
  df : w[22]=v[22]

theorem HeaderRegs.tests {v w x changed} (test : RegistersKeptBut [19] v w)
    (again_ : RegistersKeptBut changed w x) (keeps : ∀ i ∈ [3,4,53,22], i ∉ changed) : HeaderRegs v x := by
  exact ⟨congrArg (X86Proofs.Lift.Value.get 64) ((again_.get 3 (by decide) (keeps 3 (by decide))).trans (test.get 3 (by decide) (by decide))),
    congrArg (X86Proofs.Lift.Value.get 64) ((again_.get 4 (by decide) (keeps 4 (by decide))).trans (test.get 4 (by decide) (by decide))),
    congrArg (X86Proofs.Lift.Value.get 64) ((again_.get 53 (by decide) (keeps 53 (by decide))).trans (test.get 53 (by decide) (by decide))),
    (again_.get 22 (by decide) (keeps 22 (by decide))).trans (test.get 22 (by decide) (by decide))⟩

abbrev laterCall (pc : Ptr) (w args : Regs) (m : KernelData) : Call := ⟨args,memStore m (slot w) pc⟩

theorem CheckpointItem.returnSlot {c above initial inode pages body pos o rs w}
    (it : CheckpointItem c above initial inode pages body pos)
    (post : Fread.regularSpec.post c o rs) (ok : word o.values 0=1) (regs : HeaderRegs o.values w) :
    slot w=c.rsp ∧ Writable code o.store (slot w) 8 := by
  have slotEq : slot w=c.rsp := by unfold slot; rw [regs.rsp,post.1.2.1]; bv_omega
  have locals := Musl.Stdio.Exit.writableOfSpace (it.completed post ok).1.view it.locals
  exact ⟨slotEq,slotEq ▸ locals.sub (Nat.le_refl _) (by omega)⟩

theorem CheckpointItem.next {c above initial inode pages body pos o rs w args dst sz pc}
    (it : CheckpointItem c above initial inode pages body pos)
    (post : Fread.regularSpec.post c o rs) (ok : word o.values 0=1) (regs : HeaderRegs o.values w)
    (move : FreadArgs dst sz w args) (pcLow : pc.toNat<Memory.userLimit)
    (nz : sz≠0) (small : sz.toNat≤28)
    (fits : pos+(Fread.size c).toNat+sz.toNat≤(Spec.Llama2c.ckptBytes body).length)
    (lo : c.rsp.toNat+8≤dst.toNat) (hi : dst.toNat+sz.toNat≤c.rsp.toNat+above)
    (write : Writable code c.mem dst sz.toNat) :
    let d := laterCall pc w args o.store
    d.ret=pc ∧ CheckpointItem d above initial inode pages body (pos+(Fread.size c).toNat) := by
  let d := laterCall pc w args o.store
  obtain ⟨live,cursor⟩ := it.completed post ok
  obtain ⟨slotEq,wr⟩ := it.returnSlot post ok regs
  have rsp : d.rsp=c.rsp := move.2.2.2.2.1.trans slotEq
  have file : Fread.fp d=Fread.fp c := move.2.2.2.1.trans (regs.file.trans (post.1.2.2.1.trans it.rbx))
  have fs : word d.args 53=word c.args 53 :=
    (congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.2.get 53 (by decide) (by decide))).trans
      (regs.fs.trans (congrArg Prod.fst post.1.2.2.2.2.2.2.2.2))
  have push : d.mem=memStore o.store c.rsp pc := congrArg (fun p => memStore o.store p pc) slotEq
  have fr : KeptBytes o.store d.mem [(slot w,8)] := KeptBytes.store ..
  have view := fr.space.trans live.view
  obtain ⟨held,after⟩ := it.room.pushWord live cursor (slotEq ▸ wr) pc
  have ready := RefillState.nextCall (d:=d) (push ▸ held) file rsp fs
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
    rw [push,file]; exact after
  · change word args 3=_
    rw [show word args 3=word w 3 from congrArg (X86Proofs.Lift.Value.get 64) (move.2.2.2.2.2.get 3 (by decide) (by decide)),←move.2.2.2.1]
  · change args[22].get 1=0; rw [move.df,regs.df]; exact post.2.2
  · rw [rsp]; exact (Musl.Stdio.Exit.readableOfSpace view it.ret.1)

end ProvableZdr.Llama2c.ReadCheckpoint
