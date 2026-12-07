import ProvableZdr.Llama2c.Musl.Stdio.FtellEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def linked (c : Call) := memStore (pushed c) (seekSlot c) seekPC
abbrev writes (c : Call) : List Range := ranges c (spills c)++[(seekSlot c,8)]
theorem linkedFrame (c : Call) : KeptBytes c.mem (linked c) (writes c) :=
  (pushFrame c).trans (KeptBytes.store (pushed c) (seekSlot c) seekPC)

structure Child (c : Call) (v : Regs) (inner : Call) : Prop where
  stack : inner.rsp=seekSlot c
  file : word inner.args 7=fp c
  offset : word inner.args 6=0
  mode : word inner.args 2=1
  saved : CalleeSavedKept v inner.args
  memory : inner.mem=linked c

set_option maxHeartbeats 650000 in
theorem dispatch {c v} (h : Entry c) (r : Live c v) (target : word v 0=link "__stdio_seek") (mode : word v 2=1)
    (s : List (Frame KernelData)) :
    ∃ inner, Child c v inner ∧ (block 2 Fn.__ftello_unlocked.b2 v (pushed c) s).blockStep image=
      .ofOption (Thread.enterFn image "__stdio_seek" inner.args inner.mem (frames s)) := by
  have addr : Value.get 64 v[4]-8=seekSlot c := by change word v 4-8=_; rw [r.sp]; unfold seekSlot slot; dsimp; bv_omega
  have wr := (pushFrame c).writable (h.room.write 2 (by decide))
  change Value.get 64 v[0]=link "__stdio_seek" at target
  have found {n} (args : Vector (Fin n) Reg.count) :
      List.lookup (link "__stdio_seek").toNat (functionEdges place___ftello_unlocked ["__stdio_seek"] args)=some ⟨.fn "__stdio_seek",args⟩ := rfl
  have key : (dialect (σ:=KernelData) code).key ⟨64,link "__stdio_seek"⟩=(link "__stdio_seek").toNat := rfl
  have low : (link "__stdio_seek").toNat<Memory.userLimit := by decide +kernel
  rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b2_eval]
  simp only [addr,target,image_code,low,wr,and_self,↓reduceIte,key,found,CFG.Edge.eval]
  rw [Thread.transfer_call_fn_of (hk:=rfl)]
  have last {k} (xs : Vector Value k) (x : Value) : (xs.push x)[Fin.last k]=x := Vector.getElem_push_eq
  simp only [CFG.Cont.eval,Option.map_some,last]
  generalize eq : Values.select _ _ = args
  refine ⟨⟨args,_⟩,?_,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · unfold Call.rsp word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 63)[60])=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 63)[57])=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> exact r.file
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 63)[55])=_
    simp (disch := decide) only [Vector.getElem_push_lt,Vector.getElem_push_eq] <;> rfl
  · unfold word; rw [←eq,Values.getElem_select]
    change Value.get 64 ((_ : Vector Value 63)[2])=_
    simp (disch := decide) only [Vector.getElem_push_lt] <;> exact mode
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[3])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[5])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[12])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[13])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[14])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · unfold word; rw [←eq,Values.getElem_select]
      change Value.get 64 ((_ : Vector Value 63)[15])=_
      simp (disch := decide) only [Vector.getElem_push_lt]
    · apply savedControls_of_eq
      · rw [←eq,Values.getElem_select]
        change Value.get 64 ((_ : Vector Value 63)[53])=_
        simp (disch := decide) only [Vector.getElem_push_lt]
      · rw [←eq,Values.getElem_select]
        change Prelude.Execution.CallingConvention.mxcsrControlBits (Value.get 32 ((_ : Vector Value 63)[39]))=_
        simp (disch := decide) only [Vector.getElem_push_lt]

theorem Child.retGuard {c v inner} (h : Entry c) (child : Child c v inner) : inner.ret=seekPC := by
  unfold Call.ret; rw [child.memory,child.stack]
  exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((pushFrame c).writable (h.room.write 2 (by decide)))

theorem Child.retStep {c v inner o} (h : Entry c) (child : Child c v inner) (abi : inner.Returns o) (s : List (Frame KernelData)) :
    Thread.ret image (frames s) o=.next (block 3 Fn.__ftello_unlocked.b3 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) (child.retGuard h))
  unfold frames; rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

theorem Child.resume {c v inner o} (child : Child c v inner) (r : Live c v) (abi : inner.Returns o) : Live c o.values := by
  have k := child.saved.trans abi.2.2
  refine ⟨?_,k.1.trans r.file,k.2.1.trans r.bp,k.2.2.1.trans r.r12,k.2.2.2.1.trans r.r13,k.2.2.2.2.1.trans r.r14,
    k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.ctrl⟩
  rw [abi.2.1,child.stack]; unfold seekSlot slot; dsimp; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.Ftell
