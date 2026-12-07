import ProvableZdr.Llama2c.Musl.Stdio.FreadMode
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileCount

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev dataFrames (s : List (Frame KernelData)) : List (Frame KernelData) := .call "fread" 14 (some ⟨64,dataPC⟩)::s

structure DataChild (c : Call) (n : Ptr) (v : Regs) (m : KernelData) (child : Call) : Prop where
  file : word child.args 7=fp c
  dest : word child.args 6=dst c+n
  count : word child.args 2=size c-n
  sp : child.rsp=childSlot c
  saved : CalleeSavedKept v child.args
  df : child.args[22]=v[22]
  memory : child.mem=memStore m (childSlot c) dataPC

set_option maxHeartbeats 650000 in
/-- Resolve the FILE read pointer at offset 64 and call it with the
residual destination and count. The hardware return address is 0x4089be. -/
theorem dispatch {c n v m} (r : Loop c v n) (s : List (Frame KernelData))
    (pointer : Readable m (fp c+64) 8) (fn : memLoad m (fp c+64) 64=link "__stdio_read")
    (write : Writable code m (childSlot c) 8) :
    ∃ inner, DataChild c n v m inner ∧ (block 13 Fn.fread.b13 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__stdio_read" inner.args inner.mem (dataFrames s)) := by
  let stored := memStore m (childSlot c) dataPC
  have call_ : ∃ args, (block 13 Fn.fread.b13 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__stdio_read" args stored (dataFrames s)) ∧ DataChild c n v m ⟨args,stored⟩ := by
    rw [Thread.blockStep_enter lookup,Fn.fread.b13_eval]
    have file : Value.get 64 v[5]=fp c := r.file
    have sp : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot; bv_omega
    rw [file,sp,fn,image_code]
    have low : (link "__stdio_read").toNat<Memory.userLimit := by decide +kernel
    rw [ite_eq_left ⟨⟨write,low⟩,pointer⟩]
    have key : (dialect (σ:=KernelData) code).key ⟨64,link "__stdio_read"⟩=(place_fread.sym "__stdio_read").toNat := rfl
    simp only [key,functionEdges,List.map_cons,List.map_nil,List.lookup,beq_self_eq_true,CFG.Edge.eval]
    rw [Thread.transfer_call_fn_of (hk:=rfl)]
    have last {n} (xs : Vector Value n) (x : Value) : (xs.push x)[Fin.last n]=x := Vector.getElem_push_eq
    simp only [CFG.Cont.eval,Option.map_some,last]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨?_,?_,?_,?_,?_,?_,rfl⟩
    · unfold word; rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[59]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · unfold word; rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[57]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> exact r.dest
    · unfold word; rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[55]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> exact r.remaining
    · unfold Call.rsp word; rw [Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 65)[62]) = _
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
    · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · unfold word; rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[3]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · unfold word; rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[5]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · unfold word; rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[12]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · unfold word; rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[13]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · unfold word; rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[14]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · unfold word; rw [Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 65)[15]) = _
        simp (disch := decide) only [Vector.getElem_push_lt]
      · apply savedControls_of_eq
        · rw [Values.getElem_select]
          change Value.get 64 ((_ : Vector Value 65)[53]) = _
          simp (disch := decide) only [Vector.getElem_push_lt]
        · rw [Values.getElem_select]
          change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 65)[39])) = _
          simp (disch := decide) only [Vector.getElem_push_lt]
    · rw [Values.getElem_select]
      change (_ : Vector Value 65)[22] = _
      simp (disch := decide) only [Vector.getElem_push_lt]
  obtain ⟨args,step,child⟩ := call_
  exact ⟨⟨args,stored⟩,child,step⟩

theorem DataChild.guard {c n v m inner} (h : DataChild c n v m inner) (wr : Writable code m (childSlot c) 8) :
    inner.ret=dataPC := by
  unfold Call.ret; rw [h.memory,h.sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr

theorem DataChild.restore {c n v m a} (h : DataChild c n v m a.caller) (r : Loop c v n)
    {o rs} (out : ReadFile.Post a o rs) : Loop c o.values n := by
  obtain ⟨abi,df,_⟩ := out
  apply r.keep (h.saved.trans abi.2.2) _ (df.trans h.df)
  rw [abi.2.1,h.sp,r.sp]; unfold childSlot; bv_omega

theorem DataChild.returnStep {c n v m a} (h : DataChild c n v m a.caller)
    (wr : Writable code m (childSlot c) 8) {o rs} (out : ReadFile.Post a o rs) (s : List (Frame KernelData)) :
    Thread.ret image (dataFrames s) o = .next (block 14 Fn.fread.b14 o.values o.store s) := by
  have tag := out.1.1.trans (congrArg (fun x => some (⟨64,x⟩ : Value)) (h.guard wr))
  have guard : Frame.accepts (some ⟨64,dataPC⟩) o.tag=true := by rw [tag]; rfl
  rw [Thread.ret_call_of_accepts guard,Thread.enter_of_func lookup]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fread
