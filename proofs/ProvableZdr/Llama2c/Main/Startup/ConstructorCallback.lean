import ProvableZdr.Llama2c.Main.ScopedSteps
import ProvableZdr.Llama2c.Main.Startup.InitBlocks
import ProvableZdr.Llama2c.Musl.Fn.Clones

namespace ProvableZdr.Llama2c.Main.Startup.Constructor
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
set_option maxRecDepth 16000

def names : List Sym := ["libc_start_main_stage2","__libc_start_init","_init","frame_dummy","register_tm_clones"]

private noncomputable abbrev dummyAt (c : Call) : Thread KernelData :=
  ⟨"frame_dummy",0,0,⟨c.args,Fn.frame_dummy.b0 place_frame_dummy,c.mem⟩,[]⟩
private noncomputable abbrev regAt (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"register_tm_clones",i,0,⟨v,body place_register_tm_clones,m⟩,[]⟩
private theorem dummyFn : image.func "frame_dummy"=some (Fn.frame_dummy.ir place_frame_dummy) :=
  Image.ofList_func (code:=Img.code) namesNodup (e:=⟨Fn.frame_dummy.fn,place_frame_dummy⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="frame_dummy")) rfl

/-- Retain the two exact source blocks before the clone callback returns.
    Its ABI postcondition is the one of the frozen callback contract. -/
theorem clonePath (c : Call) (ready : c.Returnable) (s : List (Frame KernelData)) :
    ∃ t u o, Thread.enterFn image "frame_dummy" c.args c.mem s=some t ∧
      ScopedSteps image names 11 t u ∧ u.fn∈names ∧ u.step image=Thread.ret image s o ∧ Crt.cloneStatusSpec.post c o := by
  have clone : image.func "register_tm_clones"=some (Fn.register_tm_clones.ir place_register_tm_clones) := Crt.CloneAction.lookup .register
  have ent : Thread.enterFn image "frame_dummy" c.args c.mem []=some (dummyAt c) := by
    rw [Thread.enterFn_of_func dummyFn]; rfl
  have front : ∃ v, (dummyAt c).blockStep image=.next (regAt 0 Fn.register_tm_clones.b0 v c.mem) ∧ word v 4=c.rsp := by
    refine ⟨?_,?move,?_⟩
    case move => rw [Thread.blockStep_enter dummyFn,Fn.frame_dummy.b0_eval,Thread.transfer_jump_fn,
        Thread.enterFn_of_func clone]; rfl
    · rfl
  obtain ⟨v,first,sp⟩ := front
  obtain ⟨w,second,wsp⟩ : ∃ w, (regAt 0 Fn.register_tm_clones.b0 v c.mem).blockStep image=
      .next (regAt 3 Fn.register_tm_clones.b3 w c.mem) ∧ word w 4=word v 4 := by
    refine ⟨?_,?move,?_⟩
    case move => rw [Thread.blockStep_enter clone,Crt.registerEval,ite_eq_left (by decide),Thread.transfer_jump_local,
        Thread.enter_of_blocks clone (b:=3) (body:=Fn.register_tm_clones.b3 place_register_tm_clones) rfl]; rfl
    · rfl
  let u := regAt 3 Fn.register_tm_clones.b3 w c.mem
  have ret : ∃ o, u.step image=.done o := by
    have sp' : w[4].get 64=c.rsp := wsp.trans sp
    have rd : Readable c.mem (w[4].get 64) 8 := sp' ▸ ready.1
    have low : (memLoad c.mem (w[4].get 64) 64).toNat<Memory.userLimit := sp' ▸ ready.2
    rw [Thread.step_last (t:=u) clone (by change ¬1<1; decide)]
    change ∃ o, Thread.transfer image _ _ _ ((Fn.register_tm_clones.b3 place_register_tm_clones).eval _ w c.mem)=_
    rw [Fn.register_tm_clones.b3_eval]
    simp only [rd,low,and_self,↓reduceIte,Thread.transfer_returned]
    exact ⟨_,rfl⟩
  obtain ⟨o,done_⟩ := ret
  have p : ScopedSteps image names 2 (dummyAt c) _ := ScopedSteps.ofCount (StepsN.of_blockStep (F:=Fn.frame_dummy.ir place_frame_dummy) dummyFn first)
    dummyFn (by change 2≤2; decide) (by change "frame_dummy"∈names; decide)
  have q : ScopedSteps image names 9 _ u := ScopedSteps.ofCount (StepsN.of_blockStep (F:=Fn.register_tm_clones.ir place_register_tm_clones) clone second)
    clone (by change 9≤9; decide) (by change "register_tm_clones"∈names; decide)
  have path := p.trans q
  obtain ⟨t,z,enter,⟨_,last,_,steps,zdone⟩,post⟩ := Crt.frameDummyStatus c c.args c.mem ⟨⟨rfl,rfl⟩,ready⟩
  obtain rfl := Option.some.inj (enter.symm.trans ent)
  obtain rfl := StepsN.done_unique path.steps done_ steps zdone
  refine ⟨(dummyAt c).withStack s,u.withStack s,o,?_,path.append s,by change "register_tm_clones"∈names; decide,
    (step_done_withStack done_ s).2,post⟩
  rw [Thread.enterFn_stack (stack:=[]) s,ent]; rfl

end ProvableZdr.Llama2c.Main.Startup.Constructor
