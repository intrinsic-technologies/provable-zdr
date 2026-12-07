import ProvableZdr.Llama2c.Musl.Stdio.FwritexTail

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

section
attribute [local cfg_eval] movR64R64Effect_components
attribute [local cfg_eval ↓] exec_callMemRex_kernel_ptr
attribute [local cfg_eval] callMemRexPtr callMemRexLen Operand.read_mem_external Op.state_external_kernel

theorem_by lineSiteEval (cm : CodeMap) (mem : KernelData) (π : Placement) (v : CFG.Values Value Reg.count) :
    (Fn.__fwritex.b14 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl
end

abbrev linePC : Ptr := 0x408cc1
abbrev lineFrames (s : List (Frame KernelData)) := Frame.call "__fwritex" 15 (some ⟨64,linePC⟩)::s

structure LineChild (c : Call) (n : Ptr) (v : Regs) (m : KernelData) (inner : Call) : Prop where
  stack : inner.rsp=childSlot c
  file : word inner.args 7=fp c
  source : word inner.args 6=src c
  count : word inner.args 2=n
  saved : CalleeSavedKept v inner.args
  df : inner.args[22]=v[22]
  memory : inner.mem=memStore m (childSlot c) linePC

set_option maxHeartbeats 750000 in
theorem lineDispatch {c v m n} (r : Registers c v) (amount : word v 3=n) (f : FileAccess m (fp c)) (first : Bool)
    (ptr : field m (fp c) 72 64=link (writer first)) (wr : Writable code m (childSlot c) 8) (s : List (Frame KernelData)) :
    ∃ inner, LineChild c n v m inner ∧ (block 14 Fn.__fwritex.b14 v m s).blockStep image=
      .ofOption (Thread.enterFn image (writer first) inner.args inner.mem (lineFrames s)) := by
  have addr : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have file : Value.get 64 v[12]=fp c := r.file
  have target : memLoad m (fp c+72) 64=link (writer first) := ptr
  have rd := f.readAt 72 8 (by decide) (by decide)
  change Readable m (fp c+72) 8 at rd
  have low : (link (writer first)).toNat<Memory.userLimit := by cases first <;> decide +kernel
  have key : (dialect (σ:=KernelData) code).key ⟨64,link (writer first)⟩=(link (writer first)).toNat := rfl
  rw [Thread.blockStep_enter lookup,lineSiteEval]
  simp only [file,addr,target,image_code,wr,rd,low,and_self,↓reduceIte,key,foundWriter,CFG.Edge.eval]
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
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> exact r.source
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 65)[55]) = _
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> exact amount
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

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
