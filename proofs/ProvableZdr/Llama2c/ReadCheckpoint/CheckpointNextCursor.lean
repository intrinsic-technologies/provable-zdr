import ProvableZdr.Llama2c.ReadCheckpoint.HeaderPush
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCursor

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

theorem RefillState.expired {c above initial inode pages body m k}
    (h : RefillState c above initial inode pages body m true) (times : TimersExpired m k) :
    RefillState c above initial inode pages body k true := by
  have view := congrArg (fun sp : Option AddressSpace => sp.getD {}) times.memory.1
  have load := Musl.memLoad_of_memory times.memory.1 times.memory.2.1
  obtain ⟨pos,bound,off⟩ := h.position
  exact h.move (h.toRefillKernel.expired times) view (h.file.ofFields view (fun off bits _ => load _ _))
    trivial ⟨pos,bound,off.expired times⟩ times.memory.2.2.1
    (by unfold Musl.errnoSlot; rw [load])

theorem RefillState.nextHeader {c d above initial inode pages body o log pos} {pc : Ptr}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (cursor : BufferCursor c.mem (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos)
    (post : Fread.Timer.regularSpec.post c o log) (one : word o.values 0=1)
    (slot : Writable code c.mem c.rsp 8) (push : d.mem=memStore o.store c.rsp pc)
    (fp : Fread.fp d=Fread.fp c) (rsp : d.rsp=c.rsp) (fs : word d.args 53=word c.args 53) :
    RefillState d above initial inode pages body d.mem true ∧
    BufferCursor d.mem (Fread.fp d) inode (Spec.Llama2c.ckptBytes body) (pos+(Fread.size c).toNat) := by
  have cur := start.timerReturnedCursor h whole en below statics fits cursor post one
  obtain ⟨nominal,_,result,_,times,same⟩ := post
  have values := congrArg (fun x : Fdopen.Out => x.values) same
  change o.values=nominal.values at values
  rw [values] at one
  cases result with
  | full past _ =>
    have live := ((start.timerHistory h whole en below statics past).2).expired times
    obtain ⟨held,after⟩ := h.pushWord live cur (Musl.Stdio.Exit.writableOfSpace live.view slot) pc
    exact ⟨RefillState.nextCall (push ▸ held) fp rsp fs,by rw [fp,push]; exact after⟩
  | sticky _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
  | stopped _ _ _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim

end ProvableZdr.Llama2c.ReadCheckpoint
