import ProvableZdr.Llama2c.Musl.Stdio.FcloseCallback
import ProvableZdr.Llama2c.Img.Evals226

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

inductive Hook where | unlist | lock | unlock | getln | file deriving DecidableEq

def Hook.source : Hook → Nat
  | .unlist => 12
  | .lock => 13
  | .unlock => 19
  | .getln => 20
  | .file => 21

def Hook.target : Hook → Sym
  | .unlist => "__unlist_locked_file"
  | .lock => "__ofl_lock"
  | .unlock => "__ofl_unlock"
  | .getln => "free"
  | .file => "free"

def Hook.pc : Hook → Ptr
  | .unlist => 0x408490
  | .lock => 0x408495
  | .unlock => 0x4084c1
  | .getln => 0x4084cd
  | .file => 0x4084d5

def Hook.cost : Hook → Nat
  | .unlist => 2
  | .lock => 1
  | .unlock => 1
  | .getln => 2
  | .file => 2

noncomputable def Hook.body : Hook → Placement → Body KernelData
  | .unlist => Fn.fclose.b12
  | .lock => Fn.fclose.b13
  | .unlock => Fn.fclose.b19
  | .getln => Fn.fclose.b20
  | .file => Fn.fclose.b21

noncomputable def Hook.resumeBody : Hook → Placement → Body KernelData
  | .unlist => Fn.fclose.b13
  | .lock => Fn.fclose.b14
  | .unlock => Fn.fclose.b20
  | .getln => Fn.fclose.b21
  | .file => Fn.fclose.b22

def Hook.arg (c : Call) (m : KernelData) : Hook → Option Ptr
  | .unlist | .file => some (fp c)
  | .getln => some (field m (fp c) 168 64)
  | .lock | .unlock => none

structure HookArgs (site : Hook) (c : Call) (m : KernelData) (v : Regs) (inner : Call) : Prop where
  store : inner.mem=called c m site.pc
  sp : inner.rsp=childSlot c
  regs : CalleeSavedKept v inner.args
  arg : ∀ p, site.arg c m=some p → word inner.args 7=p

theorem HookArgs.guard {i c m v inner} (h : HookArgs i c m v inner) (write : Writable code m (childSlot c) 8) :
    inner.ret=i.pc := by
  unfold Call.ret; rw [h.store,h.sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ write

theorem HookArgs.back {i c m v inner o} (h : HookArgs i c m v inner) (r : Live c v) (ret : inner.Returns o) :
    Live c o.values ∧ word o.values 5=word v 5 := by
  have regs := h.regs.trans ret.2.2
  exact ⟨⟨⟨by rw [ret.2.1,h.sp]; unfold childSlot Fflush.childSlot slot; dsimp; bv_omega,
    regs.2.2.2.1.trans r.r13,regs.2.2.2.2.1.trans r.r14,regs.2.2.2.2.2.1.trans r.r15,
    regs.2.2.2.2.2.2.trans r.ctrl⟩,regs.1.trans r.bx⟩,regs.2.1⟩

/-- The direct post-close callees all share the RSP-32 return slot. The two
free calls receive the actual getln pointer and the FILE pointer respectively. -/
theorem dispatch (i : Hook) {c v m} (r : Live c v) (wr : Writable code m (childSlot c) 8)
    (rd : i=.getln → Readable m (fp c+168) 8) (s : List (Frame KernelData)) :
    ∃ inner, (block i.source i.body v m s).blockStep image=.ofOption
      (Thread.enterFn image i.target inner.args inner.mem (frame (i.source+1) i.pc::s)) ∧ HookArgs i c m v inner := by
  have addr : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot Fflush.childSlot slot; dsimp; bv_omega
  have bx : Value.get 64 v[3]=fp c := r.bx
  cases i with
  | unlist =>
    rw [Thread.blockStep_enter lookup,show Hook.body .unlist=Fn.fclose.b12 from rfl,Fn.fclose.b12_eval,addr,image_code,ite_eq_left wr]
    refine ⟨⟨_,_⟩,rfl,rfl,rfl,CalleeSavedKept.refl _,?_⟩
    intro p hp; cases hp; exact bx
  | lock =>
    rw [Thread.blockStep_enter lookup,show Hook.body .lock=Fn.fclose.b13 from rfl,Fn.fclose.b13_eval,addr,image_code,ite_eq_left wr]
    refine ⟨⟨_,_⟩,rfl,rfl,rfl,CalleeSavedKept.refl _,?_⟩
    intro p hp; contradiction
  | unlock =>
    rw [Thread.blockStep_enter lookup,show Hook.body .unlock=Fn.fclose.b19 from rfl,Fn.fclose.b19_eval,addr,image_code,ite_eq_left wr]
    refine ⟨⟨_,_⟩,rfl,rfl,rfl,CalleeSavedKept.refl _,?_⟩
    intro p hp; contradiction
  | getln =>
    rw [Thread.blockStep_enter lookup,show Hook.body .getln=Fn.fclose.b20 from rfl,Fn.fclose.b20_eval,addr,bx,ite_eq_left (rd rfl),image_code,ite_eq_left wr]
    refine ⟨⟨_,_⟩,rfl,rfl,rfl,CalleeSavedKept.refl _,?_⟩
    intro p hp; cases hp; rfl
  | file =>
    rw [Thread.blockStep_enter lookup,show Hook.body .file=Fn.fclose.b21 from rfl,Fn.fclose.b21_eval,addr,image_code,ite_eq_left wr]
    refine ⟨⟨_,_⟩,rfl,rfl,rfl,CalleeSavedKept.refl _,?_⟩
    intro p hp; cases hp; exact bx

theorem Hook.enter (i : Hook) (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread.enter image "fclose" (i.source+1) v m s=some (block (i.source+1) i.resumeBody v m s) := by
  rw [Thread.enter_of_func lookup]; cases i <;> rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
