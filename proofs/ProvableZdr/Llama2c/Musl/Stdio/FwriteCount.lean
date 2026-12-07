import ProvableZdr.Llama2c.Musl.Stdio.FwriteReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev resultItems (c : Call) (sent : Ptr) : Ptr :=
  if total c=sent then items c else BitVec.ofNat 64 (sent.toNat/(width c).toNat)

structure Resume (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-56
  items : word v 3=Fwrite.items c
  width : word v 5=Fwrite.width c
  total : word v 14=Fwrite.total c
  ctrl : savedControls v=savedControls c.args

theorem Child.resume {c inner o} (h : Child c inner) (abi : inner.Returns o) : Resume c o.values := by
  obtain ⟨_,sp,bx,bp,_,_,r14,_,ctrl⟩ := abi
  refine ⟨?_,bx.trans h.saveItems,bp.trans h.saveWidth,r14.trans h.saveTotal,ctrl.trans h.ctrl⟩
  rw [sp,h.sp]; unfold linkSlot StackWords.slot; dsimp; bv_omega

/-- The short write branch divides the number of written bytes by the
original item width. The full write branch returns the original item count. -/
theorem finish {c v m} (regs : Resume c v) (frame : Fgets.ExitFrame c m) (bound : (word v 0).toNat≤(total c).toNat) :
    ∃ o, ExecWithin image 16 (block 3 Fn.fwrite.b3 v m) o ∧ c.Returns o ∧
      word o.values 0=resultItems c (word v 0) ∧ o.store=m := by
  let sent := word v 0
  have save : ∃ w, (block 3 Fn.fwrite.b3 v m).blockStep image = .next (block 4 Fn.fwrite.b4 w m) ∧
      Resume c w ∧ word w 13=sent := by
    rw [Thread.blockStep_enter lookup,Fn.fwrite.b3_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fwrite.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨regs.sp,regs.items,regs.width,regs.total,regs.ctrl⟩,rfl⟩
  obtain ⟨w,first,wr,amount⟩ := save
  have n : Value.get 64 w[13]=sent := amount
  have requested : Value.get 64 w[14]=total c := wr.total
  by_cases complete : total c=sent
  · have step : ∃ x, (block 4 Fn.fwrite.b4 w m).blockStep image = .next (block 6 Fn.fwrite.b6 x m) ∧
        word x 4=c.rsp-56 ∧ word x 3=items c ∧ savedControls x=savedControls c.args := by
      rw [Thread.blockStep_enter lookup,Fn.fwrite.b4_eval,requested,n,complete]
      simp only [cmpSpec_ZF,beq_self_eq_true,↓reduceIte]
      change ∃ x, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fwrite.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,wr.sp,wr.items,wr.ctrl⟩
    obtain ⟨x,step,sp,res,ctrl⟩ := step
    obtain ⟨o,done_,abi,val,store⟩ := epilogue_step frame sp ctrl
    exact ⟨o,ExecWithin.step lookup (N:=1) (by decide) (by decide) first
      (ExecWithin.step lookup (N:=2) (by decide) (by decide) step (ExecWithin.doneAt lookup done_ (by decide : (Fn.fwrite.counts 6).length≤13))),
      abi,(val.trans res).trans (ite_eq_left complete).symm,store⟩
  · have test : ∃ x, (block 4 Fn.fwrite.b4 w m).blockStep image = .next (block 5 Fn.fwrite.b5 x m) ∧
        word x 4=c.rsp-56 ∧ word x 5=width c ∧ word x 13=sent ∧ savedControls x=savedControls c.args := by
      rw [Thread.blockStep_enter lookup,Fn.fwrite.b4_eval,requested,n]
      simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr complete,Bool.false_eq_true,↓reduceIte]
      change ∃ x, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fwrite.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,wr.sp,wr.width,amount,wr.ctrl⟩
    obtain ⟨x,test,sp,bp,got,ctrl⟩ := test
    have nonzero : width c≠0 := by
      intro zero
      have t : total c=0 := by unfold total; rw [zero]; bv_omega
      have equal : sent=0 := BitVec.eq_of_toNat_eq (by rw [t] at bound; exact Nat.le_zero.mp bound)
      exact complete (t.trans equal.symm)
    have z : ((0 : Ptr) ++ sent).toNat=sent.toNat := by simp [BitVec.toNat_append]
    have valid : DivDefined ((0 : Ptr) ++ sent) (width c) :=
      ⟨nonzero,by rw [z]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) sent.isLt⟩
    have div : ∃ y, (block 5 Fn.fwrite.b5 x m).blockStep image = .next (block 6 Fn.fwrite.b6 y m) ∧
        word y 4=c.rsp-56 ∧ word y 3=BitVec.ofNat 64 (sent.toNat/(width c).toNat) ∧ savedControls y=savedControls c.args := by
      change Value.get 64 x[13]=sent at got
      change Value.get 64 x[5]=width c at bp
      rw [Thread.blockStep_enter lookup,Fn.fwrite.b5_eval,got,bp,ite_eq_left valid]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fwrite.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,sp,by change (divResult ((0 : Ptr) ++ sent) (width c)).1=_; simp [divResult],ctrl⟩
    obtain ⟨y,divide,sp,res,ctrl⟩ := div
    obtain ⟨o,done_,abi,val,store⟩ := epilogue_step frame sp ctrl
    exact ⟨o,ExecWithin.step lookup (N:=1) (by decide) (by decide) first
      (ExecWithin.step lookup (N:=2) (by decide) (by decide) test
        (ExecWithin.step lookup (N:=4) (by decide) (by decide) divide (ExecWithin.doneAt lookup done_ (by decide : (Fn.fwrite.counts 6).length≤9)))),
      abi,(val.trans res).trans (ite_eq_right complete).symm,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwrite
