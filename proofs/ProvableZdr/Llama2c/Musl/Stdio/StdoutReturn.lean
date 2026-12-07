import ProvableZdr.Llama2c.Musl.Stdio.StdoutEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev Out := CFG.Output Value KernelData Reg.count

def writes (c : Call) : List Range := [(word c.args 7+72,8),(c.rsp-16,8),(word c.args 7+144,4),(c.rsp-32,8)]

structure Activation where
  caller : Call
  space : AddressSpace
  tty : TtyId

def writer (a : Activation) (inner : Call) : WriteRequest.Activation := ⟨inner,1,a.space,a.tty⟩

structure Ready (a : Activation) : Prop where
  file : FileRep a.caller.mem (word a.caller.args 7) .stdout
  access : FileAccess a.caller.mem (word a.caller.args 7)
  window : Window a.caller a.space
  env : Environment a.caller a.tty
  ret : a.caller.Returnable
  spill : Writable code a.caller.mem (a.caller.rsp-32) 8
  separate : ∀ r∈writes a.caller, Apart a.caller.mem a.caller.rsp 8 r.1 r.2
  child : ∀ tid before raw k m, AfterIoctl a.caller a.space tid before raw k m → ∀ inner,
    Child a.caller raw m inner → WriteRequest.Ready (writer a inner) ∧
      ∀ r∈WriteRequest.footprint inner, Apart inner.mem a.caller.rsp 8 r.1 r.2

private theorem modeFrame (c : Call) (raw : Ptr) (m : KernelData) :
    KeptBytes m (lineMode c raw m) [(word c.args 7+144,4)] := by
  unfold lineMode; split
  · exact KeptBytes.refl _ _
  · exact KeptBytes.store ..

theorem Ready.geometry {a tid before raw k m} (h : Ready a) (io : AfterIoctl a.caller a.space tid before raw k m) :
    Writable code m (word a.caller.args 7+144) 4 ∧ Writable code m (a.caller.rsp-32) 8 := by
  have view := (io.memory h.window).1
  have wr {p n} (w : Writable code a.caller.mem p n) : Writable code m p n :=
    ⟨w.1,Accessible.of_space' view w.2.1,fun x hx => Apart.of_space' view (w.2.2 x hx)⟩
  exact ⟨wr (h.access.writeAt 144 4 (by decide) (by decide)),wr h.spill⟩

theorem Ready.childMemory {a tid before raw k m inner} (h : Ready a)
    (io : AfterIoctl a.caller a.space tid before raw k m) (child : Child a.caller raw m inner) :
    inner.ret=0x40f15a ∧ Memory.space inner.mem=Memory.space a.caller.mem ∧
      memLoad inner.mem a.caller.rsp 64=a.caller.ret ∧
      inner.mem.current=m.current ∧ inner.mem.tasks=m.tasks := by
  let c := a.caller
  have view := (io.memory h.window).1
  have flag := modeFrame c raw m
  have push := KeptBytes.store (lineMode c raw m) (c.rsp-32) (0x40f15a : Ptr)
  have away (r) (hr : r∈writes c) := Apart.of_space' view (h.separate r hr)
  have start := (io.memory h.window).2 c.rsp 64 h.ret.1.1
    (h.separate (word c.args 7+72,8) (by simp [writes,c])) (h.separate (c.rsp-16,8) (by simp [writes,c]))
  have preserved := flag.load (a:=c.rsp) (n:=64) h.ret.1.1 (by simpa using away _ (show (word c.args 7+144,4)∈writes c by simp [writes,c]))
  have awayPush := Apart.of_space' flag.space (away _ (show (c.rsp-32,8)∈writes c by simp [writes,c]))
  have outer := push.load (a:=c.rsp) (n:=64) h.ret.1.1 (by simpa using awayPush)
  change memLoad inner.mem inner.rsp 64=_ ∧ _
  rw [child.stack,child.memory]
  refine ⟨memLoad_memStore_kernel code (lineMode c raw m) (c.rsp-32) (by decide) (by decide) (0x40f15a : Ptr) (flag.writable (h.geometry io).2),
    push.space.trans (flag.space.trans view),outer.trans (preserved.trans start),?_⟩
  obtain ⟨_,pushed⟩ := push.eq
  obtain ⟨_,marked⟩ := flag.eq
  change (childStore c raw m).current=m.current ∧ (childStore c raw m).tasks=m.tasks
  unfold childStore
  rw [pushed,marked]; exact ⟨rfl,rfl⟩

theorem hardwareReturn (o : Out) (s : List (Frame KernelData)) (tag : o.tag=some ⟨64,0x40f15a⟩) :
    Thread.ret image (frames s) o=.next (block 6 Fn.__stdout_write.b6 o.values o.store s) := by
  unfold frames
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

/-- The child preserves the outer return slot across its syscall. The final
ADD and RET restore the caller's stack and pass the child's RAX through. -/
theorem epilogue {a tid before raw k m inner o rs} (h : Ready a)
    (io : AfterIoctl a.caller a.space tid before raw k m) (child : Child a.caller raw m inner)
    (post : WriteRequest.Post (writer a inner) o rs) :
    ∃ final, ExecWithin image 2 (block 6 Fn.__stdout_write.b6 o.values o.store []) final ∧
      a.caller.Returns final ∧ word final.values 0=word o.values 0 ∧ final.store=o.store := by
  obtain ⟨ready,apart⟩ := h.child _ _ _ _ _ io _ child
  obtain ⟨returns,view,_,load⟩ := post.boundary ready
  obtain ⟨_,innerView,original,_⟩ := h.childMemory io child
  have sp := returns.2.1
  change word o.values 4=inner.rsp+8 at sp
  have rsp : Value.get 64 o.values[4]+24=a.caller.rsp := by change word o.values 4+24=_; rw [sp,child.stack]; bv_omega
  have ret : memLoad o.store a.caller.rsp 64=a.caller.ret := (load a.caller.rsp 64 h.ret.1.1 apart).trans original
  have rd : Readable o.store a.caller.rsp 8 := ⟨h.ret.1.1,Accessible.of_space' (view.trans innerView) h.ret.1.2⟩
  have step : ∃ out, (block 6 Fn.__stdout_write.b6 o.values o.store []).blockStep image=.done out ∧
      a.caller.Returns out ∧ word out.values 0=word o.values 0 ∧ out.store=o.store := by
    rw [Thread.blockStep_enter lookup,Fn.__stdout_write.b6_eval,rsp,ret]
    simp only [rd,h.ret.2,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,child.abi.trans returns.2.2⟩,rfl,rfl⟩
    change Value.get 64 o.values[4]+32=a.caller.rsp+8; bv_omega
  obtain ⟨out,step,abi,rax,store⟩ := step
  exact ⟨_,ExecWithin.doneAt lookup step (by decide : (Fn.__stdout_write.counts 6).length≤2),abi,rax,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.StdoutWrite

