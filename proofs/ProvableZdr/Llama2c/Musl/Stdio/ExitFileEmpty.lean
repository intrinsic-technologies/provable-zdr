import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

structure Footer (c : Call) (m : KernelData) : Prop where
  readBx : Readable m (c.rsp-8) 8
  bx : memLoad m (c.rsp-8) 64=word c.args 3
  readTag : Readable m c.rsp 8
  tag : memLoad m c.rsp 64=c.ret
  low : c.ret.toNat<Memory.userLimit

theorem finish {c m v} (h : Footer c m) (r : Live c v) :
    ∃ o, ExecWithin image 2 (block 8 Fn.close_file.b8 v m) o ∧ c.Returns o ∧ o.store=m := by
  have sp : Value.get 64 v[4]=c.rsp-8 := r.sp
  have old : Value.get 64 v[4]+8=c.rsp := by rw [sp]; bv_omega
  have done_ : ∃ o, (block 8 Fn.close_file.b8 v m).blockStep image=.done o ∧ c.Returns o ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.close_file.b8_eval,old,sp,ite_eq_left h.readBx]
    simp only [h.readTag,h.tag,h.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,?_,h.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩
    change c.rsp-8+16=c.rsp+8; bv_omega
  obtain ⟨o,step,post⟩ := done_; exact ⟨o,ExecWithin.doneAt lookup step (by decide),post⟩

structure EmptyRoom (c : Call) : Prop where
  entry : Room c
  ret : c.Returnable
  read : Readable c.mem (c.rsp-8) 8
  apart : Apart c.mem c.rsp 8 (c.rsp-8) 8
  write : drained c.mem (fp c)
  input : consumed c.mem (fp c)

def emptySpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ EmptyRoom c
  post c o := c.Returns o ∧ o.store=pushed c

/-- A consumed input FILE or a drained output FILE takes no callback. The
linked exit helper returns with just its saved RBX word written. -/
theorem emptyWithin : SatisfiesWithin image "close_file" emptySpec (fun _ => 16) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,h⟩; change Call at c
  obtain ⟨t,w,ent,front,r⟩ := enter h.entry []
  have f := WriteRequest.fileAccessOfSpace h.entry.access (pushFrame c).space
  obtain ⟨v,step,reg⟩ := writeTest (m:=pushed c) r f []
  have noWrite : drained (pushed c) (fp c) := by
    unfold drained; rw [h.entry.pushedField 40 64 (by decide) (by decide),h.entry.pushedField 56 64 (by decide) (by decide)]; exact h.write
  rw [ite_eq_left noWrite] at step
  obtain ⟨u,go,live,_,_⟩ := readTest (m:=pushed c) reg f []
  have noRead : consumed (pushed c) (fp c) := by
    unfold consumed; rw [h.entry.pushedField 8 64 (by decide) (by decide),h.entry.pushedField 16 64 (by decide) (by decide)]; exact h.input
  rw [ite_eq_left noRead] at go
  have footer : Footer c (pushed c) := ⟨(pushFrame c).readable h.read,
    memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.entry.write,(pushFrame c).readable h.ret.1,
    memLoad_memStore_apart_kernel _ _ h.ret.1.1 h.apart,h.ret.2⟩
  obtain ⟨o,done_,post⟩ := finish footer live
  exact ⟨_,o,ent,front.exec ((StepsLe.blockAt lookup step (n:=3) (by decide)).exec
    ((StepsLe.blockAt lookup go (n:=4) (by decide)).exec done_)),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
