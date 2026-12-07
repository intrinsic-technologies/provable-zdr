import ProvableZdr.Llama2c.Main.Cleanup.StdinCallback
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileEmpty
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep

namespace ProvableZdr.Llama2c.Main.Cleanup.StdinClose

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.ExitFile
open Spec.Llama2c

/-- The FILE and the two stack words used by close_file. Both values of the
input cursor comparison are admitted. -/
structure Entry (c : Call) : Prop where
  room : Room c
  file : FileRep c.mem (fp c) .stdin
  ret : c.Returnable
  read : Readable c.mem (c.rsp-8) 8
  apart : Apart c.mem c.rsp 8 (c.rsp-8) 8

abbrev offset (c : Call) := field c.mem (fp c) 8 64 - field c.mem (fp c) 16 64

private theorem footer {c} (h : Entry c) : Footer c (pushed c) :=
  ⟨(pushFrame c).readable h.read, memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.room.write,
    (pushFrame c).readable h.ret.1, memLoad_memStore_apart_kernel _ _ h.ret.1.1 h.apart, h.ret.2⟩

set_option maxHeartbeats 900000 in
private theorem seekTail {c v m} (r : ExitFile.Live c v) (f : FileAccess m (fp c)) (foot : Footer c m)
    (target : field m (fp c) 80 64 = link "__stdio_seek") (stack : List (Frame KernelData)) :
    ∃ w, (block 5 Fn.close_file.b5 v m stack).blockStep image =
        .ofOption (Thread.enterFn image "__stdio_seek" w m stack) ∧
      word w 7 = fp c ∧ word w 6 = word v 6 - word v 0 ∧ word w 2 = 1 ∧
      word w 4 = c.rsp ∧ CalleeSavedKept c.args w := by
  have file : Value.get 64 v[3] = fp c := r.pointer
  have sp : Value.get 64 v[4] = c.rsp-8 := r.sp
  have nextSp : c.rsp-8+8 = c.rsp := by bv_omega
  have rd := f.readAt 80 8 (by decide) (by decide)
  change Readable m (fp c+80) 8 at rd
  change memLoad m (fp c+80) 64 = link "__stdio_seek" at target
  have low : (link "__stdio_seek").toNat < Memory.userLimit := by decide +kernel
  have found {n} (a : Vector (Fin n) Reg.count) :
      List.lookup (link "__stdio_seek").toNat (functionEdges place_close_file ["__stdio_seek"] a) =
        some ⟨.fn "__stdio_seek",a⟩ := rfl
  have key : (dialect (σ:=KernelData) code).key ⟨64,link "__stdio_seek"⟩ = (link "__stdio_seek").toNat := rfl
  rw [Thread.blockStep_enter lookup, Fn.close_file.b5_eval]
  simp only [file,sp,rd,target,foot.readBx,low,↓reduceIte,image_code,key,found,CFG.Edge.eval,Thread.transfer_jump_fn]
  generalize selected : Values.select _ _ = w
  refine ⟨w,rfl,?_,?_,?_,?_,?_⟩
  · unfold word
    rw [←selected,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 68)[57]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
    rfl
  · unfold word
    rw [←selected,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 68)[55]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
    rfl
  · unfold word
    rw [←selected,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 68)[61]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
    rfl
  · unfold word
    rw [←selected,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 68)[64]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
    exact nextSp
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold word
      rw [←selected,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 68)[63]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq]
      exact foot.bx
    · unfold word
      rw [←selected,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 68)[5]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
      exact r.bp
    · unfold word
      rw [←selected,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 68)[12]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
      exact r.r12
    · unfold word
      rw [←selected,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 68)[13]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
      exact r.r13
    · unfold word
      rw [←selected,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 68)[14]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
      exact r.r14
    · unfold word
      rw [←selected,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 68)[15]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
      exact r.r15
    · apply Eq.trans _ r.ctrl
      apply savedControls_of_eq
      · rw [←selected,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 68)[53]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · rw [←selected,Values.getElem_select]
        change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 68)[39])) = _
        simp (disch := decide) only [Vector.getElem_push_lt]

private theorem abiOfKeep {v w : Regs} (keep : Keep v w) : CalleeSavedKept v w := by
  obtain ⟨bx,_,bp,r12,r13,r14,r15,ctrl⟩ := keep
  exact ⟨congrArg (Value.get 64) bx, congrArg (Value.get 64) bp, congrArg (Value.get 64) r12,
    congrArg (Value.get 64) r13, congrArg (Value.get 64) r14, congrArg (Value.get 64) r15, ctrl⟩

/-- With equal input cursors the helper reaches its return in 16 instructions. -/
theorem consumedReturn {c} (h : Entry c) (empty : consumed c.mem (fp c)) :
    ∃ t o, Thread.enterFn image "close_file" c.args c.mem [] = some t ∧
      ExecWithin image 16 t o ∧ c.Returns o ∧ o.store = pushed c := by
  exact emptyWithin c _ _ ⟨⟨rfl,rfl⟩,h.room,h.ret,h.read,h.apart,
    h.file.noPendingWrite (by decide) (by decide),empty⟩

/-- With unread bytes the helper restores its caller's stack and tail-calls the
linked seek routine. The first syscall carries the two physical cursors' difference. -/
theorem unreadRequest {c} (h : Entry c) (unread : ¬consumed c.mem (fp c)) (stack : List (Frame KernelData)) :
    ∃ t x args, Thread.enterFn image "close_file" c.args c.mem stack = some t ∧
      StepsLe image 25 t (Seek.callee 1 Fn.__lseek.b1 x (pushed c) stack) ∧
      (Seek.callee 1 Fn.__lseek.b1 x (pushed c) stack).blockStep image =
        .kernel args (pushed c) (.block "__lseek" 1 2 stack) ∧
      callNumber args = 8 ∧ (callArguments args).arg1 = 0 ∧
      (callArguments args).arg2 = offset c ∧ (callArguments args).arg3 = SEEK_CUR ∧
      argsOk (callNumber args).toNat (callArguments args) = true ∧
      word args 4 = c.rsp ∧ CalleeSavedKept c.args args := by
  obtain ⟨t,w,ent,front,live⟩ := enter h.room stack
  have file : FileAccess (pushed c) (fp c) := WriteRequest.fileAccessOfSpace h.room.access (pushFrame c).space
  obtain ⟨v,step,reg⟩ := writeTest (m:=pushed c) live file stack
  have clean : drained (pushed c) (fp c) := by
    unfold drained
    rw [h.room.pushedField 40 64 (by decide) (by decide), h.room.pushedField 56 64 (by decide) (by decide)]
    exact h.file.noPendingWrite (by decide) (by decide)
  rw [ite_eq_left clean] at step
  obtain ⟨u,go,live',pos,rend⟩ := readTest (m:=pushed c) reg file stack
  have dirty : ¬consumed (pushed c) (fp c) := by
    unfold consumed
    rw [h.room.pushedField 8 64 (by decide) (by decide), h.room.pushedField 16 64 (by decide) (by decide)]
    exact unread
  rw [ite_eq_right dirty] at go
  have seek : field (pushed c) (fp c) 80 64 = link "__stdio_seek" :=
    (h.room.pushedField 80 64 (by decide) (by decide)).trans h.file.callbacks.2.1
  obtain ⟨a,tail,ptr,delta,mode,sp,abi⟩ := seekTail live' file (footer h) seek stack
  have read := file.readAt 120 4 (by decide) (by decide)
  obtain ⟨q,x,args,entered,path,sys,num,first,off,third,keep,_⟩ :=
    Seek.requestRaw a (pushed c) stack (ptr ▸ read)
  rw [entered] at tail
  have reached := ((front.trans (StepsLe.blockAt lookup step (n:=3) (by decide))).trans
    (StepsLe.blockAt lookup go (n:=4) (by decide))).trans (StepsLe.blockAt lookup tail (n:=6) (by decide))
  have fd : memLoad (pushed c) (word a 7+120) 32 = 0 := by
    rw [ptr]
    exact (h.room.pushedField 120 32 (by decide) (by decide)).trans h.file.descriptor
  have zero : (callArguments args).arg1 = 0 := by rw [first,fd] <;> rfl
  have cur : (callArguments args).arg3 = SEEK_CUR := by rw [third,mode] <;> rfl
  refine ⟨t,x,args,ent,reached.trans path,sys,num,zero,?_,cur,?_,?_,?_⟩
  · rw [off,delta,pos,rend,h.room.pushedField 8 64 (by decide) (by decide),
      h.room.pushedField 16 64 (by decide) (by decide)]
  · rw [num]; exact stdinSeekAllowed _ zero cur
  · exact (congrArg (Value.get 64) keep.2.1).trans sp
  · exact abi.trans (abiOfKeep keep)

/-- On the recorded ESPIPE reply the actual syscall-return registers and memory
give back the original close_file return word, RSP and callee-saved state.
The only additional writes are musl's errno-normalization footprint. -/
theorem unreadReturn {c : Call} (h : Entry c) {args captured scope : Regs} {m : KernelData}
    (sp : word args 4 = c.rsp) (abi : CalleeSavedKept c.args args)
    (capture : Keep args captured) (resumed : ReturnedRegs captured Syscalls.Errno.ESPIPE.result scope)
    (space : m.currentSpace? = (pushed c).currentSpace?) (backing : m.backing = (pushed c).backing)
    (room : Musl.SyscallRetErrorOk image.code (scope,m)) :
    ∃ o, ExecWithin image 16 (Seek.callee 2 Fn.__lseek.b2 scope m []) o ∧
      c.Returns o ∧ word o.values 0 = -1 ∧ KeptBytes m o.store (errnoWrites ⟨scope,m⟩) ∧
      memLoad o.store (Musl.errnoSlot m (word scope 53)) 32 = 29 := by
  let resume : Call := ⟨scope,m⟩
  have keep := capture.trans (KernelStep.returned_keeps resumed)
  have rsp : resume.rsp = c.rsp := (congrArg (Value.get 64) keep.2.1).trans sp
  have foot := footer h
  have tag : resume.ret = c.ret := by
    change memLoad m resume.rsp 64 = _
    rw [rsp]
    exact (Musl.memLoad_of_memory space backing _ _).trans foot.tag
  have rd : Readable m resume.rsp 8 := by
    rw [rsp]
    exact ⟨foot.readTag.1, Accessible.of_space' (congrArg (·.getD {}) space) foot.readTag.2⟩
  obtain ⟨o,path,ret,minus,kept,errno⟩ := stdinCallbackReturn resume
    ⟨rd,tag ▸ foot.low⟩ (congrArg (Value.get 64) resumed.1) room
  exact ⟨o,path,⟨ret.1.trans (by rw [tag]),ret.2.1.trans (congrArg (·+8) rsp),
    (abi.trans (abiOfKeep keep)).trans ret.2.2⟩,minus,kept,errno⟩

end ProvableZdr.Llama2c.Main.Cleanup.StdinClose
