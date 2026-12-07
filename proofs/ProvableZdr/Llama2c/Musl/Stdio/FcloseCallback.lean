import ProvableZdr.Llama2c.Musl.Stdio.FcloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem foundClose {n} (a : Vector (Fin n) Reg.count) :
    List.lookup (link "__stdio_close").toNat (functionEdges place_fclose ["__stdio_close"] a)=some ⟨.fn "__stdio_close",a⟩ := rfl

set_option maxHeartbeats 800000 in
/-- Resolve the one indirect callback after fflush, carrying its result in EBP. -/
theorem close {c v m} (r : Live c v) (access : FileAccess m (fp c)) (cb : field m (fp c) 24 64=link "__stdio_close")
    (wr : Writable code m (childSlot c) 8) (s : List (Frame KernelData)) :
    ∃ inner t, Thread.enterFn image "__stdio_close" inner.args inner.mem (frame 3 closePC::s)=some t ∧
      StepsLe image 3 (block 2 Fn.fclose.b2 v m s) t ∧ Child c inner m closePC ∧
      word inner.args 5=((word v 0).setWidth 32).setWidth 64 := by
  have addr : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot Fflush.childSlot slot; dsimp; bv_omega
  have file : Value.get 64 v[3]=fp c := r.bx
  have rd : Readable m (fp c+24) 8 := access.readAt 24 8 (by decide) (by decide)
  have target : memLoad m (fp c+24) 64=link "__stdio_close" := cb
  have low : (link "__stdio_close").toNat<Memory.userLimit := by decide +kernel
  have key : (dialect (σ:=KernelData) code).key ⟨64,link "__stdio_close"⟩=(link "__stdio_close").toNat := rfl
  have jump : ∃ inner, Child c inner m closePC ∧ word inner.args 5=((word v 0).setWidth 32).setWidth 64 ∧
      (block 2 Fn.fclose.b2 v m s).blockStep image=.ofOption (Thread.enterFn image "__stdio_close" inner.args inner.mem (frame 3 closePC::s)) := by
    rw [Thread.blockStep_enter lookup,Fn.fclose.b2_eval]
    simp only [file,addr,target,image_code,wr,rd,low,and_self,↓reduceIte,key,foundClose,CFG.Edge.eval]
    rw [Thread.transfer_call_fn_of (hk:=rfl)]
    have last {k} (xs : Vector Value k) (x : Value) : (xs.push x)[Fin.last k]=x := Vector.getElem_push_eq
    simp only [CFG.Cont.eval,Option.map_some,last]
    generalize eq : Values.select _ _ = args
    refine ⟨⟨args,_⟩,?_,?_,rfl⟩
    · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
      · unfold Call.rsp word; rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[60])=_
        simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
      · unfold word; rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[55])=_
        simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
      · unfold word; rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[3])=_
        simp (disch := decide) only [Vector.getElem_push_lt]; exact r.bx
      · unfold word; rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[13])=_
        simp (disch := decide) only [Vector.getElem_push_lt]; exact r.r13
      · unfold word; rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[14])=_
        simp (disch := decide) only [Vector.getElem_push_lt]; exact r.r14
      · unfold word; rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[15])=_
        simp (disch := decide) only [Vector.getElem_push_lt]; exact r.r15
      · apply Eq.trans _ r.ctrl
        apply savedControls_of_eq
        · rw [←eq,Values.getElem_select]
          change Value.get 64 ((_ : Vector Value 63)[53])=_
          simp (disch := decide) only [Vector.getElem_push_lt]
        · rw [←eq,Values.getElem_select]
          change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 63)[39]))=_
          simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[57])=_
      simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  obtain ⟨inner,child,bp,jump⟩ := jump
  have ent : ∃ t, Thread.enterFn image "__stdio_close" inner.args inner.mem (frame 3 closePC::s)=some t := by
    rw [Thread.enterFn_of_func Close.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := ent; rw [ent] at jump
  exact ⟨inner,t,ent,StepsLe.blockAt lookup jump (by decide),child,bp⟩

abbrev unlistPC : Ptr := 0x408490

theorem nonpermanent {c v m kind} (r : Live c v) (rep : FileRep m (fp c) kind)
    (file : kind=.checkpoint ∨ kind=.tokenizer) (ax : word v 0=0) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 3 (block 3 Fn.fclose.b3 v m s) (block 12 Fn.fclose.b12 w m s) ∧
      Live c w ∧ word w 5=((word v 5).setWidth 32).setWidth 64 := by
  have comb : ∃ u, (block 3 Fn.fclose.b3 v m s).blockStep image=.next (block 4 Fn.fclose.b4 u m s) ∧
      Live c u ∧ word u 5=((word v 5).setWidth 32).setWidth 64 := by
    rw [Thread.blockStep_enter lookup,Fn.fclose.b3_eval]; unfold word at ax; rw [ax]
    refine ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,?_⟩
    simp [word]
  obtain ⟨u,go,r',bp⟩ := comb
  have rd : Readable m (fp c) 1 := rep.readable.sub (Nat.le_refl _) (by unfold fileBytes; omega)
  have flag : ((memLoad m (fp c) 8) &&& 1)=0 := by
    have flags : memLoad m (fp c) 32 &&& ~~~48=8 := by
      rcases file with rfl|rfl <;> simpa [field,FileKind.baseFlags] using rep.flags
    have bit := congrArg (fun f : BitVec 32 => f.getLsbD 0) flags
    rw [BitVec.getLsbD_and] at bit
    change (BitVec.getLsbD (memLoad m (fp c) 32) 0 && true)=false at bit
    simp only [Bool.and_true] at bit
    have low : (memLoad m (fp c) 32).extractLsb' 0 8=memLoad m (fp c) 8 := by
      simpa using LinuxUserProofs.VM.extractLsb'_memLoad m (fp c) (n:=32) 0 8 (by decide) (by decide) (by decide)
    change memLoad m (fp c) 8 &&& BitVec.twoPow 8 0=0
    rw [←low,BitVec.and_twoPow]
    rw [BitVec.getLsbD_eq_getElem (h:=by decide)] at bit
    simp [bit]
  have next : ∃ w, (block 4 Fn.fclose.b4 u m s).blockStep image=.next (block 12 Fn.fclose.b12 w m s) ∧
      Live c w ∧ word w 5=word u 5 := by
    have bx : Value.get 64 u[3]=fp c := r'.bx
    rw [Thread.blockStep_enter lookup,Fn.fclose.b4_eval,bx,ite_eq_left rd,flag]
    exact ⟨_,rfl,⟨⟨r'.sp,r'.r13,r'.r14,r'.r15,r'.ctrl⟩,r'.bx⟩,rfl⟩
  obtain ⟨w,branch,reg,val⟩ := next
  exact ⟨w,(StepsLe.blockAt lookup go (n:=1) (by decide)).trans (StepsLe.blockAt lookup branch (n:=2) (by decide)),reg,val.trans bp⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
