import ProvableZdr.Llama2c.Musl.Stdio.FcloseFast
import ProvableZdr.Llama2c.Musl.Stdio.ListAddFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure LockRoom (c : Call) (m : KernelData) : Prop where
  rd : Readable m (childSlot c) 8
  wr : Writable code m (childSlot c) 8
  innerRd : Readable m (childSlot c-16) 8
  innerWr : Writable code m (childSlot c-16) 8
  separate : Apart m (childSlot c) 8 (childSlot c-16) 8
  flag : Readable m ListAdd.need 1 ∧ memLoad m ListAdd.need 8=0
  apart : Apart m ListAdd.need 1 (childSlot c) 8 ∧ Apart m ListAdd.need 1 (childSlot c-16) 8

def lockStore (c : Call) (m : KernelData) := memStore (called c m Hook.lock.pc) (childSlot c-16) (0x408d79 : Ptr)

theorem acquire {c v m} (r : Live c v) (h : LockRoom c m) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 13 (block 13 Fn.fclose.b13 v m s) (block 14 Fn.fclose.b14 w (lockStore c m) s) ∧
      Live c w ∧ word w 0=ListAdd.head ∧ word w 5=word v 5 := by
  have held := KeptBytes.store m (childSlot c) Hook.lock.pc
  have pre (inner : Call) (a : HookArgs .lock c m v inner) : OpenList.spec.pre inner inner.args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,a.returnable h.rd h.wr,?_,?_,?_,?_,?_,?_⟩
    · rw [a.sp,a.store]; exact held.readable h.innerRd
    · rw [a.sp,a.store]; exact held.writable h.innerWr
    · rw [a.sp,a.store]; exact Apart.of_space' held.space h.separate
    · rw [a.store]; exact held.readable h.flag.1
    · rw [a.store]; exact (memLoad_memStore_apart_kernel m _ (by decide) h.apart.1).trans h.flag.2
    · rw [a.sp,a.store]; exact Apart.of_space' held.space h.apart.2
  obtain ⟨inner,o,args,post,path,reg,bp⟩ := runHook .lock (S:=OpenList.spec) id OpenList.within r h.wr (fun e => nomatch e)
    pre (fun _ _ z => z.1) s
  have eq : o.store=lockStore c m := by
    have store : o.store=OpenList.saved inner := post.2.1
    rw [store,OpenList.saved,args.sp,args.store]; rfl
  rw [eq] at path; exact ⟨_,path,reg,post.2.2,bp⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
