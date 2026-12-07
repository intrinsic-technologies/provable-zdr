import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriterTail
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFlush

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Stdio Stdio.Vfprintf

theorem foundSnFlush {n} (a : Vector (Fin n) Reg.count) :
    List.lookup snWritePC.toNat (functionEdges place_vfprintf ["__stdio_write","__stdout_write","sn_write"] a)=
      some ⟨.fn "sn_write",a⟩ := by rfl

set_option maxHeartbeats 750000 in
/-- The pending output flush calls FILE.write with a null source and zero new bytes. -/
theorem snFlushDispatch {c v m} (r : Vfprintf.Live c v) (f : FileAccess m (stream c))
    (ptr : field m (stream c) 72 64=snWritePC) (wr : Writable code m (coreSlot c) 8) (s : List (Frame KernelData)) :
    ∃ inner, WriterChild c v m inner ∧ (block 10 Fn.vfprintf.b10 v m s).blockStep image=
      .ofOption (Thread.enterFn image "sn_write" inner.args inner.mem (writeFrames s)) := by
  have addr : Value.get 64 v[4]-8=coreSlot c := by change word v 4-8=_; rw [r.sp]
  have file : Value.get 64 v[3]=stream c := r.stream
  have target : memLoad m (stream c+72) 64=snWritePC := ptr
  have rd := f.readAt 72 8 (by decide) (by decide)
  change Readable m (stream c+72) 8 at rd
  have low : snWritePC.toNat<Memory.userLimit := by decide +kernel
  have key : (dialect (σ:=KernelData) code).key ⟨64,snWritePC⟩=snWritePC.toNat := rfl
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b10_eval]
  simp only [file,addr,target,image_code,wr,rd,low,and_self,↓reduceIte,key,foundSnFlush,CFG.Edge.eval]
  rw [Thread.transfer_call_fn_of (hk:=rfl)]
  have last {k} (xs : Vector Value k) (x : Value) : (xs.push x)[Fin.last k]=x := Vector.getElem_push_eq
  simp only [CFG.Cont.eval,Option.map_some,last]
  generalize eq : Values.select _ _ = args
  refine ⟨⟨args,_⟩,?_,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
  · unfold Call.rsp word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 65)[62]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 65)[59]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 65)[57]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 65)[55]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[3]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[5]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[12]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[13]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[14]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[15]) = _
      simp (disch := decide) only [Vector.getElem_push_lt]
    · apply savedControls_of_eq
      · rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[53]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · rw [←eq,Values.getElem_select]
        change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 65)[39])) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
  · rw [←eq,Values.getElem_select]
    change (_ : Vector Value 65)[22]=_
    simp (disch := decide) only [Vector.getElem_push_lt]

structure SnFlushEntry (c : Call) (m : KernelData) : Prop where
  file : FileAccess m (stream c)
  old : Readable m (oldBuffer c) 8
  nonnull : memLoad m (oldBuffer c) 64≠0
  target : field m (stream c) 72 64=snWritePC
  push : Writable code m (coreSlot c) 8

theorem snFlushRouteDF {c core mid} (child : CoreChild c core (stream c)) (bp : word core.args 5=0) (abi : core.Returns mid)
    (h : SnFlushEntry c mid.store) (s : List (Frame KernelData)) :
    ∃ inner, FlushAt c mid inner ∧ inner.args[22]=mid.values[22] ∧ ∀ t, Thread.enterFn image "sn_write" inner.args inner.mem (writeFrames s)=some t →
      StepsLe image 7 (block 8 Fn.vfprintf.b8 mid.values mid.store s) t := by
  have r := child.live abi
  have first : ∃ v, (block 8 Fn.vfprintf.b8 mid.values mid.store s).blockStep image=.next (block 9 Fn.vfprintf.b9 v mid.store s) ∧
      Vfprintf.Live c v ∧ word v 5=0 ∧ (word v 15).setWidth 32=(word mid.values 0).setWidth 32 ∧ v[22]=mid.values[22] := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b8_eval]
    exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,abi.2.2.2.1.trans bp,by simp [word],rfl⟩
  obtain ⟨v,start,l,b,ax,df⟩ := first
  have sp : Value.get 64 v[4]=base c := l.sp
  have rd : Readable mid.store (base c+24) 8 := h.old
  have ne : memLoad mid.store (base c+24) 64≠0 := h.nonnull
  have step : ∃ w, (block 9 Fn.vfprintf.b9 v mid.store s).blockStep image=.next (block 10 Fn.vfprintf.b10 w mid.store s) ∧
      Vfprintf.Live c w ∧ word w 5=0 ∧ (word w 15).setWidth 32=(word mid.values 0).setWidth 32 ∧ w[22]=mid.values[22] := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b9_eval,sp,ite_eq_left rd]
    simp only [cmpSpec_ZF,beq_iff_eq,ite_eq_right ne]
    exact ⟨_,rfl,⟨l.sp,l.stream,l.r12,l.r13,l.r14,l.ctrl⟩,b,ax,df⟩
  obtain ⟨w,next,live,lock,val,wdf⟩ := step
  obtain ⟨inner,k,call⟩ := snFlushDispatch live h.file h.target h.push s
  have keep := k.saved
  refine ⟨inner,⟨k.stack,k.file,k.source,k.count,keep.1.trans live.stream,keep.2.1.trans lock,keep.2.2.1.trans live.r12,
      keep.2.2.2.1.trans live.r13,keep.2.2.2.2.1.trans live.r14,?_,keep.2.2.2.2.2.2.trans live.ctrl,k.memory⟩,k.df.trans wdf,?_⟩
  · rw [keep.2.2.2.2.2.1]; exact val
  · intro t entered; rw [entered] at call
    exact ((StepsLe.blockAt lookup start (n:=1) (by decide)).trans (StepsLe.blockAt lookup next (n:=2) (by decide))).trans
      (StepsLe.blockAt lookup call (n:=4) (by decide))

theorem snFlushRoute {c core mid} (child : CoreChild c core (stream c)) (bp : word core.args 5=0) (abi : core.Returns mid)
    (h : SnFlushEntry c mid.store) (s : List (Frame KernelData)) :
    ∃ inner, FlushAt c mid inner ∧ ∀ t, Thread.enterFn image "sn_write" inner.args inner.mem (writeFrames s)=some t →
      StepsLe image 7 (block 8 Fn.vfprintf.b8 mid.values mid.store s) t := by
  obtain ⟨inner,at_,_,path⟩ := snFlushRouteDF child bp abi h s
  exact ⟨inner,at_,path⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
