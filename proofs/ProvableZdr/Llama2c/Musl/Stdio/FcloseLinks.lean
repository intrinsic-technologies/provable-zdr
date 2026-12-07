import ProvableZdr.Llama2c.Musl.Stdio.FcloseCallback
import ProvableZdr.Llama2c.Img.Evals226
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Skip a null previous link, or repair the next link of that neighbor. -/
theorem previousLink {c v m p n s} (r : Live c v)
    (rd : Readable m (fp c+104) 8) (link : memLoad m (fp c+104) 64=p)
    (fields : p≠0 → Readable m (fp c+112) 8 ∧ memLoad m (fp c+112) 64=n ∧ Writable code m (p+112) 8) :
    ∃ w, StepsLe image 5 (block 14 Fn.fclose.b14 v m s)
      (block 16 Fn.fclose.b16 w (if p=0 then m else memStore m (p+112) n) s) ∧
      Live c w ∧ word w 0=word v 0 ∧ word w 5=word v 5 := by
  have bx : Value.get 64 v[3]=fp c := r.bx
  by_cases empty : p=0
  · rw [ite_eq_left empty]
    have go : ∃ w, (block 14 Fn.fclose.b14 v m s).blockStep image=.next (block 16 Fn.fclose.b16 w m s) ∧
        Live c w ∧ word w 0=word v 0 ∧ word w 5=word v 5 := by
      rw [Thread.blockStep_enter lookup,Fn.fclose.b14_eval,bx,ite_eq_left rd,link]
      rw [empty]
      exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,rfl,rfl⟩
    obtain ⟨w,path,rest⟩ := go; exact ⟨w,StepsLe.blockAt lookup path (by decide),rest⟩
  · rw [ite_eq_right empty]
    have go : ∃ w, (block 14 Fn.fclose.b14 v m s).blockStep image=.next (block 15 Fn.fclose.b15 w m s) ∧
        Live c w ∧ word w 0=word v 0 ∧ word w 5=word v 5 ∧ word w 2=p := by
      rw [Thread.blockStep_enter lookup,Fn.fclose.b14_eval,bx,ite_eq_left rd,link]
      simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,empty,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fclose.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,rfl,rfl,rfl⟩
    obtain ⟨w,go,reg,ax,bp,dx⟩ := go
    obtain ⟨read,val,write⟩ := fields empty
    have run : ∃ u, (block 15 Fn.fclose.b15 w m s).blockStep image=.next (block 16 Fn.fclose.b16 u (memStore m (p+112) n) s) ∧
        Live c u ∧ word u 0=word v 0 ∧ word u 5=word v 5 := by
      have bx' : Value.get 64 w[3]=fp c := reg.bx
      unfold word at dx
      rw [Thread.blockStep_enter lookup,Fn.fclose.b15_eval,bx',dx,ite_eq_left read,val,image_code,ite_eq_left write]
      exact ⟨_,rfl,⟨⟨reg.sp,reg.r13,reg.r14,reg.r15,reg.ctrl⟩,reg.bx⟩,ax,bp⟩
    obtain ⟨u,run,rest⟩ := run
    exact ⟨u,(StepsLe.blockAt lookup go (n:=3) (by decide)).trans (StepsLe.blockAt lookup run (n:=2) (by decide)),rest⟩

/-- Skip a null next link, or repair the previous link of that neighbor. -/
theorem nextLink {c v m p n s} (r : Live c v)
    (rd : Readable m (fp c+112) 8) (link : memLoad m (fp c+112) 64=p)
    (fields : p≠0 → Readable m (fp c+104) 8 ∧ memLoad m (fp c+104) 64=n ∧ Writable code m (p+104) 8) :
    ∃ w, StepsLe image 5 (block 16 Fn.fclose.b16 v m s)
      (block 18 Fn.fclose.b18 w (if p=0 then m else memStore m (p+104) n) s) ∧
      Live c w ∧ word w 0=word v 0 ∧ word w 5=word v 5 := by
  have bx : Value.get 64 v[3]=fp c := r.bx
  by_cases empty : p=0
  · rw [ite_eq_left empty]
    have go : ∃ w, (block 16 Fn.fclose.b16 v m s).blockStep image=.next (block 18 Fn.fclose.b18 w m s) ∧
        Live c w ∧ word w 0=word v 0 ∧ word w 5=word v 5 := by
      rw [Thread.blockStep_enter lookup,Fn.fclose.b16_eval,bx,ite_eq_left rd,link]
      rw [empty]
      exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,rfl,rfl⟩
    obtain ⟨w,path,rest⟩ := go; exact ⟨w,StepsLe.blockAt lookup path (by decide),rest⟩
  · rw [ite_eq_right empty]
    have go : ∃ w, (block 16 Fn.fclose.b16 v m s).blockStep image=.next (block 17 Fn.fclose.b17 w m s) ∧
        Live c w ∧ word w 0=word v 0 ∧ word w 5=word v 5 ∧ word w 2=p := by
      rw [Thread.blockStep_enter lookup,Fn.fclose.b16_eval,bx,ite_eq_left rd,link]
      simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,empty,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fclose.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,rfl,rfl,rfl⟩
    obtain ⟨w,go,reg,ax,bp,dx⟩ := go
    obtain ⟨read,val,write⟩ := fields empty
    have run : ∃ u, (block 17 Fn.fclose.b17 w m s).blockStep image=.next (block 18 Fn.fclose.b18 u (memStore m (p+104) n) s) ∧
        Live c u ∧ word u 0=word v 0 ∧ word u 5=word v 5 := by
      have bx' : Value.get 64 w[3]=fp c := reg.bx
      unfold word at dx
      rw [Thread.blockStep_enter lookup,Fn.fclose.b17_eval,bx',dx,ite_eq_left read,val,image_code,ite_eq_left write]
      exact ⟨_,rfl,⟨⟨reg.sp,reg.r13,reg.r14,reg.r15,reg.ctrl⟩,reg.bx⟩,ax,bp⟩
    obtain ⟨u,run,rest⟩ := run
    exact ⟨u,(StepsLe.blockAt lookup go (n:=3) (by decide)).trans (StepsLe.blockAt lookup run (n:=2) (by decide)),rest⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
