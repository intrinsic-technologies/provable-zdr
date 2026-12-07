import ProvableZdr.Llama2c.Musl.Stdio.ExitList
import ProvableZdr.Llama2c.Img.Evals524

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

inductive Site where | node | input | output deriving DecidableEq

def Site.index : Site → Nat | .node => 2 | .input => 5 | .output => 6
def Site.pc : Site → Ptr | .node => 0x411b29 | .input => 0x411b3e | .output => 0x411b4a
noncomputable def Site.body : Site → Placement → Body KernelData
  | .node => Fn.__stdio_exit.b2 | .input => Fn.__stdio_exit.b5 | .output => Fn.__stdio_exit.b6
noncomputable def Site.after_ : Site → Placement → Body KernelData
  | .node => Fn.__stdio_exit.b3 | .input => Fn.__stdio_exit.b6 | .output => Fn.__stdio_exit.b7

def Site.argument (v : Regs) (m : KernelData) (p : Ptr) : Site → Prop
  | .node => word v 3=p
  | .input => Readable m 0x417108 8 ∧ memLoad m 0x417108 64=p
  | .output => Readable m 0x417208 8 ∧ memLoad m 0x417208 64=p

structure Child (c : Call) (i : Site) (v : Regs) (m : KernelData) (ptr : Ptr) (inner : Call) : Prop where
  arg : word inner.args 7=ptr
  sp : inner.rsp=childSlot c
  saved : CalleeSavedKept v inner.args
  store : inner.mem=memStore m (childSlot c) i.pc

theorem dispatch (i : Site) {c v m p} (r : Live c v) (arg : i.argument v m p) (wr : Writable code m (childSlot c) 8)
    (s : List (Frame KernelData)) : ∃ inner t, Child c i v m p inner ∧
      Thread.enterFn image "close_file" inner.args inner.mem (frame (i.index+1) i.pc::s)=some t ∧
      StepsLe image 2 (block i.index i.body v m s) t := by
  have addr : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have jump : ∃ (args : Regs), (block i.index i.body v m s).blockStep image=.ofOption
      (Thread.enterFn image "close_file" args (memStore m (childSlot c) i.pc) (frame (i.index+1) i.pc::s)) ∧
      Child c i v m p ⟨args,memStore m (childSlot c) i.pc⟩ := by
    cases i with
    | node =>
      rw [Thread.blockStep_enter lookup,show Site.body .node=Fn.__stdio_exit.b2 from rfl,Fn.__stdio_exit.b2_eval,addr,image_code,ite_eq_left wr]
      exact ⟨_,rfl,⟨arg,rfl,CalleeSavedKept.refl _,rfl⟩⟩
    | input =>
      obtain ⟨rd,val⟩ := arg
      have ref : place___stdio_exit.pc Fn.__stdio_exit.code 9+7+(place___stdio_exit.rel32 Fn.__stdio_exit.code 2).signExtend 64=0x417108 := rfl
      rw [Thread.blockStep_enter lookup,show Site.body .input=Fn.__stdio_exit.b5 from rfl,Fn.__stdio_exit.b5_eval,ref,ite_eq_left rd,val,addr,image_code,ite_eq_left wr]
      exact ⟨_,rfl,⟨rfl,rfl,CalleeSavedKept.refl _,rfl⟩⟩
    | output =>
      obtain ⟨rd,val⟩ := arg
      have ref : place___stdio_exit.pc Fn.__stdio_exit.code 11+7+(place___stdio_exit.rel32 Fn.__stdio_exit.code 4).signExtend 64=0x417208 := rfl
      rw [Thread.blockStep_enter lookup,show Site.body .output=Fn.__stdio_exit.b6 from rfl,Fn.__stdio_exit.b6_eval,ref,ite_eq_left rd,val,addr,image_code,ite_eq_left wr]
      exact ⟨_,rfl,⟨rfl,rfl,CalleeSavedKept.refl _,rfl⟩⟩
  obtain ⟨args,go,child⟩ := jump
  let inner : Call := ⟨args,memStore m (childSlot c) i.pc⟩
  have ent : ∃ t, Thread.enterFn image "close_file" inner.args inner.mem (frame (i.index+1) i.pc::s)=some t := by
    rw [Thread.enterFn_of_func ExitFile.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := ent
  change (block i.index i.body v m s).blockStep image=.ofOption (Thread.enterFn image "close_file" inner.args inner.mem (frame (i.index+1) i.pc::s)) at go
  rw [ent] at go
  exact ⟨inner,t,child,ent,StepsLe.blockAt lookup go (by cases i <;> decide)⟩

theorem Child.resume {c i v m p inner o} (child : Child c i v m p inner) (r : Live c v)
    (wr : Writable code m (childSlot c) 8) (ret : inner.Returns o) (s : List (Frame KernelData)) :
    Live c o.values ∧ word o.values 3=word v 3 ∧
    Thread.ret image (frame (i.index+1) i.pc::s) o=.next (block (i.index+1) i.after_ o.values o.store s) := by
  have guard : inner.ret=i.pc := by unfold Call.ret; rw [child.sp,child.store]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  have accept : Frame.accepts (some ⟨64,i.pc⟩) o.tag=true := by rw [ret.1,guard]; cases i <;> rfl
  have regs := child.saved.trans ret.2.2
  refine ⟨r.kept ?_ regs,regs.1,?_⟩
  · rw [ret.2.1,child.sp,r.sp]; unfold childSlot slot; dsimp; bv_omega
  · rw [Thread.ret_call_of_accepts accept,Thread.enter_of_func lookup]; cases i <;> rfl

end ProvableZdr.Llama2c.Musl.Stdio.Exit
