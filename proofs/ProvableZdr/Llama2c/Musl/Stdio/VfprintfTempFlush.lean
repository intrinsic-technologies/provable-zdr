import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempWriter
import ProvableZdr.Llama2c.Musl.Stdio.WriteBoundary

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure FlushAt (c : Call) (mid : Out) (inner : Call) : Prop where
  sp : inner.rsp=coreSlot c
  file : word inner.args 7=stream c
  source : word inner.args 6=0
  count : word inner.args 2=0
  bx : word inner.args 3=stream c
  lock : word inner.args 5=0
  r12 : word inner.args 12=copy c
  r13 : word inner.args 13=args c
  r14 : word inner.args 14=types c
  result : (word inner.args 15).setWidth 32=(word mid.values 0).setWidth 32
  ctrl : savedControls inner.args=savedControls c.args
  memory : inner.mem=memStore mid.store (coreSlot c) writePC

structure FlushEntry (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (stream c)
  old : Readable m (oldBuffer c) 8
  nonnull : memLoad m (oldBuffer c) 64≠0
  target : field m (stream c) 72 64=link "__stdio_write"
  push : Writable code m (coreSlot c) 8

theorem flushRoute {c core mid} (child : CoreChild c core (stream c)) (bp : word core.args 5=0) (abi : core.Returns mid)
    (h : FlushEntry c mid.store) (s : List (Frame KernelData)) :
    ∃ inner, FlushAt c mid inner ∧ ∀ t, Thread.enterFn image "__stdio_write" inner.args inner.mem (writeFrames s)=some t →
      StepsLe image 7 (block 8 Fn.vfprintf.b8 mid.values mid.store s) t := by
  have r := child.live abi
  have first : ∃ v, (block 8 Fn.vfprintf.b8 mid.values mid.store s).blockStep image=.next (block 9 Fn.vfprintf.b9 v mid.store s) ∧
      Live c v ∧ word v 5=0 ∧ (word v 15).setWidth 32=(word mid.values 0).setWidth 32 := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b8_eval]
    exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,abi.2.2.2.1.trans bp,by simp [word]⟩
  obtain ⟨v,start,l,b,ax⟩ := first
  have sp : Value.get 64 v[4]=base c := l.sp
  have rd : Readable mid.store (base c+24) 8 := h.old
  have ne : memLoad mid.store (base c+24) 64≠0 := h.nonnull
  have step : ∃ w, (block 9 Fn.vfprintf.b9 v mid.store s).blockStep image=.next (block 10 Fn.vfprintf.b10 w mid.store s) ∧
      Live c w ∧ word w 5=0 ∧ (word w 15).setWidth 32=(word mid.values 0).setWidth 32 := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b9_eval,sp,ite_eq_left rd]
    simp only [cmpSpec_ZF,beq_iff_eq,ite_eq_right ne]
    exact ⟨_,rfl,⟨l.sp,l.stream,l.r12,l.r13,l.r14,l.ctrl⟩,b,ax⟩
  obtain ⟨w,next,live,lock,val⟩ := step
  obtain ⟨inner,k,call⟩ := writerDispatch live h.file h.target h.push s
  have keep := k.saved
  refine ⟨inner,⟨k.stack,k.file,k.source,k.count,keep.1.trans live.stream,keep.2.1.trans lock,keep.2.2.1.trans live.r12,
      keep.2.2.2.1.trans live.r13,keep.2.2.2.2.1.trans live.r14,?_,keep.2.2.2.2.2.2.trans live.ctrl,k.memory⟩,?_⟩
  · rw [keep.2.2.2.2.2.1]; exact val
  · intro t entered; rw [entered] at call
    exact ((StepsLe.blockAt lookup start (n:=1) (by decide)).trans (StepsLe.blockAt lookup next (n:=2) (by decide))).trans
      (StepsLe.blockAt lookup call (n:=4) (by decide))

theorem FlushAt.resume {c mid inner o} (sub : FlushAt c mid inner) (wr : Writable code mid.store (coreSlot c) 8) (abi : inner.Returns o)
    (s : List (Frame KernelData)) : Thread.ret image (writeFrames s) o=.next (block 11 Fn.vfprintf.b11 o.values o.store s) ∧
      Live c o.values ∧ word o.values 5=0 ∧ (word o.values 15).setWidth 32=(word mid.values 0).setWidth 32 := by
  have guard : inner.ret=writePC := by unfold Call.ret; rw [sub.sp,sub.memory]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have accept : Frame.accepts (some ⟨64,writePC⟩) o.tag=true := by rw [abi.1,guard]; decide
  have k := abi.2.2
  refine ⟨?_,⟨?_,k.1.trans sub.bx,k.2.2.1.trans sub.r12,k.2.2.2.1.trans sub.r13,k.2.2.2.2.1.trans sub.r14,k.2.2.2.2.2.2.trans sub.ctrl⟩,k.2.1.trans sub.lock,?_⟩
  · unfold writeFrames frame; rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func lookup]; rfl
  · rw [abi.2.1,sub.sp]; unfold coreSlot; bv_omega
  · rw [k.2.2.2.2.2.1,sub.result]

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
