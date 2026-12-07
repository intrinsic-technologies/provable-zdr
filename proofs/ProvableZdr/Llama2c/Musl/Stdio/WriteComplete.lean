import ProvableZdr.Llama2c.Musl.Stdio.WriteGate
import ProvableZdr.Llama2c.Musl.Stdio.WriteReturn
import ProvableZdr.Llama2c.Musl.Stdio.Towrite

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

structure FileRoom (c : Call) (m : KernelData) : Prop where
  fileAccess : FileAccess m (file c)
  stack : Restore c m
  apart : ∀ i : Slot, i.val≤6 ∨ i=12 → Apart m (slot c i) 8 (file c) 232

theorem FileRoom.restore {c m out} (h : FileRoom c m) (f : KeptBytes m out [(file c,232)]) : Restore c out := by
  apply h.stack.keep f
  intro i hi r hr; rw [List.mem_singleton] at hr; subst r; exact h.apart i hi

def completed (c : Call) (m : KernelData) :=
  let buf := field m (file c) 88 64
  let cap := field m (file c) 96 64
  memStore (memStore m (file c+56) buf) (file c+32) (Towrite.writePair (cap+buf) buf)

/-- When the kernel has accepted all remaining bytes, the callback resets
wbase and wpos to the buffer, sets wend to its end and returns the original byte count. -/
theorem complete {c address n remain v m} (live : Loop c address n remain v) (room : FileRoom c m) :
    ∃ o, ExecWithin image 17 (block 5 Fn.__stdio_write.b5 v m []) o ∧ c.Returns o ∧
      word o.values 0=count c ∧ o.store=completed c m ∧ KeptBytes m o.store [(file c,232)] := by
  let p := file c
  let buf := field m p 88 64
  let cap := field m p 96 64
  let one := memStore m (p+56) buf
  have f := room.fileAccess
  have first : KeptBytes m one [(p,232)] := f.storeField (KeptBytes.refl _ _) 56 64 buf (by decide) (by decide)
  have last : KeptBytes m (completed c m) [(p,232)] := f.storeField first 32 128 (Towrite.writePair (cap+buf) buf) (by decide) (by decide)
  have load := (room.restore first).length
  have rd := (room.restore first).read 12
  have sp : Value.get 64 v[4]=c.rsp-104 := live.sp
  have addr : c.rsp-104+8=c.rsp-96 := by bv_omega
  have owner : Value.get 64 v[15]=p := live.owner
  have step : ∃ w, (block 5 Fn.__stdio_write.b5 v m []).blockStep image=.next (block 6 Fn.__stdio_write.b6 w (completed c m) []) ∧
      word w 0=count c ∧ word w 4=c.rsp-104 ∧ savedControls w=savedControls c.args := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b5_eval]; dsimp only
    simp only [sp,addr,owner,image_code,writable_memStore_iff]
    erw [ite_eq_left (f.readAt 88 8 (by decide) (by decide)),ite_eq_left (f.readAt 96 8 (by decide) (by decide)),
      ite_eq_left (f.writeAt 56 8 (by decide) (by decide)),ite_eq_left rd,ite_eq_left (f.writeAt 32 16 (by decide) (by decide))]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__stdio_write.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,load,sp,live.controls⟩
  obtain ⟨w,go,rc,sw,cw⟩ := step
  obtain ⟨o,path,ret,val,mem⟩ := epilogue sw cw (room.restore last)
  exact ⟨o,(StepsLe.blockAt lookup go (by decide : max 1 (Fn.__stdio_write.counts 5).length≤9)).exec path,
    ret,val.trans rc,mem,mem ▸ last⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
