import ProvableZdr.Llama2c.Musl.Stdio.UflowRead

namespace ProvableZdr.Llama2c.Musl.Stdio.Uflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev Out := CFG.Output Value KernelData Reg.count

theorem hardwareReturn (o : Out) (s : List (Frame KernelData)) (tag : o.tag = some ⟨64,readPC⟩) :
    Thread.ret image (frames s) o = .next (block 3 Fn.__uflow.b3 o.values o.store s) := by
  unfold frames
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup___uflow]; rfl

/-- Values the caller needs after the callback has executed its syscall. -/
structure ReturnFrame (c : Call) (v : Regs) (m : KernelData) : Prop extends Saved c v where
  readSave : Readable m (slot c 8) 8
  readReturn : Readable m c.rsp 8
  savedRbx : memLoad m (slot c 8) 64 = word c.args 3
  ret : memLoad m c.rsp 64 = c.ret
  low : c.ret.toNat < Memory.userLimit

private theorem pop {c v m} (frame : ReturnFrame c v m) :
    ∃ o, ExecWithin image 3 (block 5 Fn.__uflow.b5 v m) o ∧
      c.Returns o ∧ word o.values 0 = word v 0 ∧ o.store = m := by
  have step : ∃ o, (block 5 Fn.__uflow.b5 v m).blockStep image = .done o ∧
      c.Returns o ∧ word o.values 0 = word v 0 ∧ o.store = m := by
    rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b5_eval]
    have sp : Value.get 64 v[4] = c.rsp-24 := frame.rsp
    have bx : c.rsp-24+16 = slot c 8 := by unfold slot; bv_omega
    have endSP : c.rsp-24+32 = c.rsp+8 := by bv_omega
    simp only [sp,bx,BitVec.sub_add_cancel,endSP,frame.readSave,frame.readReturn,frame.savedRbx,frame.ret,
      frame.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,frame.bp,frame.r12,frame.r13,frame.r14,frame.r15,frame.control⟩,rfl,rfl⟩
  obtain ⟨o,done_,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup___uflow done_ (by decide : (Fn.__uflow.counts 5).length ≤ 3),post⟩

/-- A callback returning one byte makes __uflow return its unsigned value.
An empty read returns C EOF without reading the local byte. -/
theorem finish {c v m} (frame : ReturnFrame c v m)
    (byte : word v 0 = 1 → Readable m (slot c 9) 1) :
    ∃ o, ExecWithin image 7 (block 3 Fn.__uflow.b3 v m) o ∧ c.Returns o ∧
      word o.values 0 = (if word v 0 = 1 then (memLoad m (slot c 9) 8).setWidth 64 else 0xffffffff) ∧
      o.store = m := by
  by_cases one : word v 0 = 1
  · rw [ite_eq_left one]
    have first : ∃ w, (block 3 Fn.__uflow.b3 v m).blockStep image = .next (block 4 Fn.__uflow.b4 w m) ∧
        ReturnFrame c w m := by
      rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b3_eval]
      change Value.get 64 v[0] = 1 at one
      simp only [one]
      change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup___uflow,Fn.__uflow.ir,Table.reduceGet?,
        Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨frame.rsp,frame.bp,frame.r12,frame.r13,frame.r14,frame.r15,frame.control⟩,
        frame.readSave,frame.readReturn,frame.savedRbx,frame.ret,frame.low⟩⟩
    obtain ⟨w,first,wf⟩ := first
    have copy : ∃ x, (block 4 Fn.__uflow.b4 w m).blockStep image = .next (block 5 Fn.__uflow.b5 x m) ∧
        ReturnFrame c x m ∧ word x 0 = (memLoad m (slot c 9) 8).setWidth 64 := by
      rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b4_eval]
      have addr : Value.get 64 w[4]+15 = slot c 9 := by change word w 4+15=_; rw [wf.rsp]; unfold slot; bv_omega
      rw [addr,ite_eq_left (byte one)]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup___uflow,Fn.__uflow.ir,Table.reduceGet?,
        Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨_,rfl,⟨⟨wf.rsp,wf.bp,wf.r12,wf.r13,wf.r14,wf.r15,wf.control⟩,
        wf.readSave,wf.readReturn,wf.savedRbx,wf.ret,wf.low⟩,?_⟩
      simp [word,Value.get]
    obtain ⟨x,copy,xf,value⟩ := copy
    obtain ⟨o,done_,abi,rc,store⟩ := pop xf
    exact ⟨o,(ExecWithin.step lookup___uflow (N:=2) (by decide) (by decide) first
      (ExecWithin.step lookup___uflow (N:=1) (by decide) (by decide) copy done_)).mono (by decide),
      abi,rc.trans value,store⟩
  · rw [ite_eq_right one]
    have first : ∃ w, (block 3 Fn.__uflow.b3 v m).blockStep image = .next (block 6 Fn.__uflow.b6 w m) ∧
        ReturnFrame c w m := by
      rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b3_eval]
      change Value.get 64 v[0] ≠ 1 at one
      simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr one]
      change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup___uflow,Fn.__uflow.ir,Table.reduceGet?,
        Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨frame.rsp,frame.bp,frame.r12,frame.r13,frame.r14,frame.r15,frame.control⟩,
        frame.readSave,frame.readReturn,frame.savedRbx,frame.ret,frame.low⟩⟩
    obtain ⟨w,first,wf⟩ := first
    have fail : ∃ x, (block 6 Fn.__uflow.b6 w m).blockStep image = .next (block 5 Fn.__uflow.b5 x m) ∧
        ReturnFrame c x m ∧ word x 0 = 0xffffffff := by
      rw [Thread.blockStep_enter lookup___uflow,Fn.__uflow.b6_eval]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup___uflow,Fn.__uflow.ir,Table.reduceGet?,
        Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨⟨wf.rsp,wf.bp,wf.r12,wf.r13,wf.r14,wf.r15,wf.control⟩,
        wf.readSave,wf.readReturn,wf.savedRbx,wf.ret,wf.low⟩,rfl⟩
    obtain ⟨x,fail,xf,val⟩ := fail
    obtain ⟨o,done_,abi,rc,store⟩ := pop xf
    exact ⟨o,ExecWithin.step lookup___uflow (N:=2) (by decide) (by decide) first
      (ExecWithin.step lookup___uflow (N:=2) (by decide) (by decide) fail done_),abi,rc.trans val,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Uflow
