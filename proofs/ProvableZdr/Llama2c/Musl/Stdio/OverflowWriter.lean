import ProvableZdr.Llama2c.Musl.Stdio.OverflowEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem foundWriter {n} (first : Bool) (a : Vector (Fin n) Reg.count) :
    List.lookup (link (WriterCase.name first)).toNat (functionEdges place___overflow ["__stdio_write","__stdout_write","sn_write"] a)=
      some ⟨.fn (WriterCase.name first),a⟩ := by cases first <;> rfl

abbrev writePC : Ptr := 0x40eef5
abbrev writeFrames (s : List (Frame KernelData)) := Frame.call "__overflow" 9 (some ⟨64,writePC⟩)::s

structure WriterChild (c : Call) (v : Regs) (m : KernelData) (inner : Call) : Prop where
  stack : inner.rsp=childSlot c
  file : word inner.args 7=fp c
  source : word inner.args 6=byteSlot c
  count : word inner.args 2=1
  saved : CalleeSavedKept v inner.args
  df : inner.args[22]=v[22]
  memory : inner.mem=memStore m (childSlot c) writePC

set_option maxHeartbeats 750000 in
/-- The overflow call sends the stack byte and a length of one to FILE.write. -/
theorem writerDispatch {c v m} (r : Live c v) (f : FileAccess m (fp c)) (first : Bool)
    (ptr : field m (fp c) 72 64=link (WriterCase.name first)) (wr : Writable code m (childSlot c) 8) (s : List (Frame KernelData)) :
    ∃ inner, WriterChild c v m inner ∧ (block 8 Fn.__overflow.b8 v m s).blockStep image=
      .ofOption (Thread.enterFn image (WriterCase.name first) inner.args inner.mem (writeFrames s)) := by
  have addr : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have source : Value.get 64 v[4]+15=byteSlot c := by change word v 4+15=_; rw [r.sp]; unfold byteSlot slot; dsimp; bv_omega
  have file : Value.get 64 v[3]=fp c := r.file
  have target : memLoad m (fp c+72) 64=link (WriterCase.name first) := ptr
  have rd := f.readAt 72 8 (by decide) (by decide)
  change Readable m (fp c+72) 8 at rd
  have low : (link (WriterCase.name first)).toNat<Memory.userLimit := by cases first <;> decide +kernel
  have key : (dialect (σ:=KernelData) code).key ⟨64,link (WriterCase.name first)⟩=(link (WriterCase.name first)).toNat := rfl
  rw [Thread.blockStep_enter lookup,Fn.__overflow.b8_eval]
  simp only [file,addr,source,target,image_code,wr,rd,low,and_self,↓reduceIte,key,foundWriter,CFG.Edge.eval]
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
    change Value.get 64 ((_ : Vector Value 65)[55]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 65)[57]) = _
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

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
