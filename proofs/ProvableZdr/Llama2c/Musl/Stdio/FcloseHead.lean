import ProvableZdr.Llama2c.Musl.Stdio.FcloseLinks
import ProvableZdr.Llama2c.Musl.Stdio.ListAddFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- fclose replaces ofl_head with FILE->next exactly when it removes the head. -/
theorem headLink {c v m n s} (r : Live c v) (ax : word v 0=ListAdd.head)
    (rd : Readable m ListAdd.head 8)
    (head : memLoad m ListAdd.head 64=fp c → Readable m (fp c+112) 8 ∧
      memLoad m (fp c+112) 64=n ∧ Writable code m ListAdd.head 8) :
    ∃ w, StepsLe image 5 (block 18 Fn.fclose.b18 v m s) (block 19 Fn.fclose.b19 w
      (if memLoad m ListAdd.head 64=fp c then memStore m ListAdd.head n else m) s) ∧
      Live c w ∧ word w 5=word v 5 := by
  have bx : Value.get 64 v[3]=fp c := r.bx
  unfold word at ax
  by_cases eq : memLoad m ListAdd.head 64=fp c
  · rw [ite_eq_left eq]
    have jump : ∃ w, (block 18 Fn.fclose.b18 v m s).blockStep image=.next (block 23 Fn.fclose.b23 w m s) ∧
        Live c w ∧ word w 0=ListAdd.head ∧ word w 5=word v 5 := by
      rw [Thread.blockStep_enter lookup,Fn.fclose.b18_eval,ax,bx,ite_eq_left rd,eq]
      simp only [cmpSpec_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,Fn.fclose.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,ax,rfl⟩
    obtain ⟨w,go,reg,ax',bp⟩ := jump
    obtain ⟨read,val,write⟩ := head eq
    have store : ∃ u, (block 23 Fn.fclose.b23 w m s).blockStep image=.next (block 19 Fn.fclose.b19 u (memStore m ListAdd.head n) s) ∧
        Live c u ∧ word u 5=word v 5 := by
      have bx' : Value.get 64 w[3]=fp c := reg.bx
      unfold word at ax'
      rw [Thread.blockStep_enter lookup,Fn.fclose.b23_eval,ax',bx',ite_eq_left read,val,image_code,ite_eq_left write]
      exact ⟨_,rfl,⟨⟨reg.sp,reg.r13,reg.r14,reg.r15,reg.ctrl⟩,reg.bx⟩,bp⟩
    obtain ⟨u,store,post⟩ := store
    exact ⟨u,(StepsLe.blockAt lookup go (n:=2) (by decide)).trans (StepsLe.blockAt lookup store (n:=3) (by decide)),post⟩
  · rw [ite_eq_right eq]
    have go : ∃ w, (block 18 Fn.fclose.b18 v m s).blockStep image=.next (block 19 Fn.fclose.b19 w m s) ∧
        Live c w ∧ word w 5=word v 5 := by
      rw [Thread.blockStep_enter lookup,Fn.fclose.b18_eval,ax,bx,ite_eq_left rd]
      simp only [cmpSpec_ZF,beq_iff_eq,eq,↓reduceIte,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,Fn.fclose.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.bx⟩,rfl⟩
    obtain ⟨u,run,post⟩ := go; exact ⟨u,StepsLe.blockAt lookup run (by decide),post⟩

theorem finish {c v m} (k : Fflush.Kept c v) (e : Fflush.ExitFrame c m) :
    ∃ o, ExecWithin image 5 (block 5 Fn.fclose.b5 v m) o ∧ c.Returns o ∧
      word o.values 0=((word v 5).setWidth 32).setWidth 64 ∧ o.store=m ∧ o.values[3].width=64 := by
  have a3 : Value.get 64 v[4]=slot c (3 : Fflush.Slot) := k.sp
  have a2 : Value.get 64 v[4]+8=slot c (2 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 v[4]+16=slot c (1 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a0 : Value.get 64 v[4]+24=slot c (0 : Fflush.Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have ret : memLoad m (slot c (0 : Fflush.Slot)) 64=c.ret := by simpa [readSaved,Fflush.spills,slot,Call.ret] using e.saved 0 (by decide)
  have step : ∃ o, (block 5 Fn.fclose.b5 v m).blockStep image=.done o ∧ c.Returns o ∧
      word o.values 0=((word v 5).setWidth 32).setWidth 64 ∧ o.store=m ∧ o.values[3].width=64 := by
    rw [Thread.blockStep_enter lookup,Fn.fclose.b5_eval,a2,a1,a0]
    simp only [a3,e.read 3 (by decide),e.read 2 (by decide),e.read 1 (by decide),e.read 0 (by decide),ret,
      e.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,e.saved 3 (by decide),e.saved 2 (by decide),e.saved 1 (by decide),k.r13,k.r14,k.r15,k.ctrl⟩,rfl,rfl,rfl⟩
    change slot c (3 : Fflush.Slot)+32=c.rsp+8; unfold slot; dsimp; bv_omega
  obtain ⟨o,done_,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
