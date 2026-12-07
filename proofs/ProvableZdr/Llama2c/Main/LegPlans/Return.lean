import ProvableZdr.Llama2c.Main.LegPlans.Sites
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Main.LegPlans
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 16000

/-- The six incoming register saves above main's 920 bytes of locals, followed
    by the hardware return word of its C runtime caller. -/
structure ReturnFrame (c : Call) (v : Regs) (m : KernelData) : Prop where
  sp : word v 4 + 968 = c.rsp
  readable : ∀ k ∈ [920,928,936,944,952,960,968], Readable m (word v 4+BitVec.ofNat 64 k) 8
  pc : memLoad m (word v 4+968) 64=c.ret
  low : c.ret.toNat < Memory.userLimit
  bx : memLoad m (word v 4+920) 64=word c.args 3
  bp : memLoad m (word v 4+928) 64=word c.args 5
  r12 : memLoad m (word v 4+936) 64=word c.args 12
  r13 : memLoad m (word v 4+944) 64=word c.args 13
  r14 : memLoad m (word v 4+952) 64=word c.args 14
  r15 : memLoad m (word v 4+960) 64=word c.args 15
  controls : savedControls v=savedControls c.args

theorem returnZero {c v m} (h : ReturnFrame c v m) :
    ∃ o : Out, ExecWithin Img.image 9 (block 30 (b30 Img.place_main) v m) o ∧
      c.Returns o ∧ word o.values 0=0 ∧ o.store=m ∧ o.values[22]=v[22] := by
  have rd (k : Nat) (hk : k∈[920,928,936,944,952,960,968]) :
      Readable m (Value.get 64 v[4]+BitVec.ofNat 64 k) 8 := h.readable k hk
  have low : (memLoad m (Value.get 64 v[4]+968) 64).toNat<Memory.userLimit := h.pc ▸ h.low
  obtain ⟨o,step,abi,rv,store,df⟩ : ∃ o : Out, (block 30 (b30 Img.place_main) v m).blockStep Img.image=.done o ∧
      c.Returns o ∧ word o.values 0=0 ∧ o.store=m ∧ o.values[22]=v[22] := by
    unfold block
    rw [Thread.blockStep_enter lookup,b30_eval]
    erw [ite_eq_left (rd 920 (by decide)),ite_eq_left (rd 928 (by decide)),ite_eq_left (rd 936 (by decide)),
      ite_eq_left (rd 944 (by decide)),ite_eq_left (rd 952 (by decide)),ite_eq_left (rd 960 (by decide)),
      ite_eq_left ⟨rd 968 (by decide),low⟩]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) h.pc,?_,
      h.bx,h.bp,h.r12,h.r13,h.r14,h.r15,h.controls⟩,rfl,rfl,rfl⟩
    change word v 4+976=c.rsp+8
    rw [←h.sp]; bv_omega
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (counts 30).length≤9),abi,rv,store,df⟩

theorem returnGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {acc c v m} (outer : Frames)
    (frame : ReturnFrame c v m) (quiet : NoArmedTimer m)
    (next : ∀ o u, ReturnThread Img.image outer o u → c.Returns o → word o.values 0=0 → o.store=m →
      o.values[22]=v[22] → Q acc u) :
    CallsSegment L tid obs Q 9 acc (bodyAt 30 (b30 Img.place_main) v m outer) := by
  obtain ⟨o,path,returned,zero,store,df⟩ := returnZero frame
  exact Musl.Stdio.CallReturn.segment path rfl outer quiet (fun loc => loc "main" _ 30 _ lookup rfl)
    (fun u h => next o u h returned zero store df)

end ProvableZdr.Llama2c.Main.LegPlans
