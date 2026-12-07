import ProvableZdr.Llama2c.Musl.Stdio.ExitDispatch
import ProvableZdr.Llama2c.Musl.Stdio.ExitStatic

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem savedWord {c} (entry : Entry c) (i : Slot) : memLoad (locked c) (slot c i) 64 =
    readSaved i (spills c) (memLoad c.mem (slot c i) 64) := by
  apply save_load c entry.room i _ _ rfl
  intro q mem; simp only [spills,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> simp

/-- The last static close is a tail jump. It sees stderr in RDI and the
original caller's complete ABI and return address after the RBX pop. -/
structure Tail (c inner : Call) : Prop where
  arg : word inner.args 7=Stdio.stderr
  sp : inner.rsp=c.rsp
  regs : CalleeSavedKept c.args inner.args
  ret : inner.ret=c.ret

theorem tail {c files m v} (h : Entry c) (init : Initial c files) (view : View c files m) (r : Live c v) (s : List (Frame KernelData)) :
    ∃ inner t, Tail c inner ∧ inner.mem=m ∧ Thread.enterFn image "close_file" inner.args inner.mem s=some t ∧
      StepsLe image 3 (block 7 Fn.__stdio_exit.b7 v m s) t := by
  obtain ⟨rd,val⟩ := view.ref init (0x417008,Stdio.stderr) (by decide)
  have sp : Value.get 64 v[4]=c.rsp-8 := r.sp
  have read : Readable m (c.rsp-8) 8 := view.readable (h.room.read 1)
  have old := view.load (c.rsp-8) (by simp [cells]) read.1
  have bx : memLoad m (c.rsp-8) 64=word c.args 3 := old.trans (by simpa [spills,readSaved,slot] using savedWord h 1)
  have original : memLoad m c.rsp 64=c.ret := by
    have rd : Readable m c.rsp 8 := view.readable (by simpa [slot] using h.room.read 0)
    exact (view.load _ (by simp [cells]) rd.1).trans (by simpa [slot,spills,readSaved,Call.ret] using savedWord h 0)
  have ref : place___stdio_exit.pc Fn.__stdio_exit.code 13+7+(place___stdio_exit.rel32 Fn.__stdio_exit.code 6).signExtend 64=0x417008 := rfl
  have jump : ∃ args, (block 7 Fn.__stdio_exit.b7 v m s).blockStep image=.ofOption (Thread.enterFn image "close_file" args m s) ∧
      word args 7=Stdio.stderr ∧ word args 4=c.rsp ∧ CalleeSavedKept c.args args := by
    change Readable m 0x417008 8 at rd; change memLoad m 0x417008 64=Stdio.stderr at val
    rw [Thread.blockStep_enter lookup,Fn.__stdio_exit.b7_eval,ref,ite_eq_left rd,val,sp,ite_eq_left read,bx]
    refine ⟨_,rfl,rfl,?_,⟨rfl,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩⟩
    change c.rsp-8+8=c.rsp; bv_omega
  obtain ⟨args,go,di,rsp,regs⟩ := jump
  let inner : Call := ⟨args,m⟩
  have ent : ∃ t, Thread.enterFn image "close_file" args m s=some t := by rw [Thread.enterFn_of_func ExitFile.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := ent; rw [ent] at go
  exact ⟨inner,t,⟨di,rsp,regs,by change memLoad m (word args 4) 64=_; rw [rsp]; exact original⟩,rfl,ent,StepsLe.blockAt lookup go (by decide)⟩

theorem Tail.returns {c inner o} (h : Tail c inner) (r : inner.Returns o) : c.Returns o :=
  ⟨h.ret ▸ r.1,h.sp ▸ r.2.1,h.regs.trans r.2.2⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
