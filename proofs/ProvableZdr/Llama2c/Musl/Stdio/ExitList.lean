import ProvableZdr.Llama2c.Musl.Stdio.ExitEntry
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem head {c m v hd} (r : Live c v) (ax : word v 0=ListAdd.head) (rd : Readable m ListAdd.head 8)
    (value : memLoad m ListAdd.head 64=hd) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 2 (block 1 Fn.__stdio_exit.b1 v m s) (block 4 Fn.__stdio_exit.b4 w m s) ∧
      Live c w ∧ word w 3=hd := by
  have step : ∃ w, (block 1 Fn.__stdio_exit.b1 v m s).blockStep image=.next (block 4 Fn.__stdio_exit.b4 w m s) ∧
      Live c w ∧ word w 3=hd := by
    unfold word at ax
    rw [Thread.blockStep_enter lookup,Fn.__stdio_exit.b1_eval,ax,ite_eq_left rd,value]
    exact ⟨_,rfl,⟨r.sp,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩
  obtain ⟨w,go,rest⟩ := step; exact ⟨_,StepsLe.blockAt lookup go (by decide),rest⟩

theorem advance {c m v p n} (r : Live c v) (bx : word v 3=p) (rd : Readable m (p+112) 8) (next : field m p 112 64=n)
    (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 1 (block 3 Fn.__stdio_exit.b3 v m s) (block 4 Fn.__stdio_exit.b4 w m s) ∧
      Live c w ∧ word w 3=n := by
  have step : ∃ w, (block 3 Fn.__stdio_exit.b3 v m s).blockStep image=.next (block 4 Fn.__stdio_exit.b4 w m s) ∧
      Live c w ∧ word w 3=n := by
    unfold word at bx; change memLoad m (p+112) 64=n at next
    rw [Thread.blockStep_enter lookup,Fn.__stdio_exit.b3_eval,bx,ite_eq_left rd,next]
    exact ⟨_,rfl,⟨r.sp,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩
  obtain ⟨w,go,rest⟩ := step; exact ⟨_,StepsLe.blockAt lookup go (by decide),rest⟩

theorem cursor {c m v p} (r : Live c v) (bx : word v 3=p) (s : List (Frame KernelData)) :
    ∃ w, (block 4 Fn.__stdio_exit.b4 v m s).blockStep image=.next
      (if p=0 then block 5 Fn.__stdio_exit.b5 w m s else block 2 Fn.__stdio_exit.b2 w m s) ∧
      Live c w ∧ word w 3=p := by
  unfold word at bx; rw [Thread.blockStep_enter lookup,Fn.__stdio_exit.b4_eval,bx]
  by_cases eq : p=0
  · rw [eq]; exact ⟨_,rfl,⟨r.sp,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,bx.trans eq⟩
  · have flag : (p==0)=false := by cases h : (p==0) with | false => rfl | true => exact False.elim (eq (eq_of_beq h))
    simp only [BitVec.and_self,Refine.testFlags_ZF,flag,eq,ite_false,Bool.not_false,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__stdio_exit.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,bx⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
