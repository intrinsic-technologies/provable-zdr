import ProvableZdr.Llama2c.Compute.Quantize.Prepared
import ProvableZdr.Llama2c.Img.Evals16

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} {c : Activation}
variable (lookup : img.func "quantize" = some (ir π)) (p : Pre img.code π c)
include lookup p

private structure PushedRegs (c : Activation) (w : Regs) : Prop where
  sp : word w 4 = c.slot 48
  count : BitVec.setWidth 32 (word w 0) = BitVec.ofNat 32 c.n
  high : BitVec.setWidth 32 (word w 2) = 0
  data : word w 13 = c.buffers.input
  desc : word w 7 = c.buffers.descriptor
  controls : savedControls w = savedControls c.call.args

private theorem saveRegs :
    ∃ w, StepsLe img 9 (atBlock 0 (b0 π) c.call.args c.call.mem) (atBlock 1 (b1 π) w (pushed p).mem) ∧
      PushedRegs c w := by
  have w8 := p.slotW (d := 8) (k := 8) (by decide) (by decide)
  have w16 := (s15 p).frame.writable (p.slotW (d := 16) (k := 8) (by decide) (by decide))
  have w24 := (s14 p).frame.writable (p.slotW (d := 24) (k := 8) (by decide) (by decide))
  have w32 := (s13 p).frame.writable (p.slotW (d := 32) (k := 8) (by decide) (by decide))
  have w40 := (s12 p).frame.writable (p.slotW (d := 40) (k := 8) (by decide) (by decide))
  have w48 := (sbp p).frame.writable (p.slotW (d := 48) (k := 8) (by decide) (by decide))
  dsimp only [s15,s14,s13,s12,sbp,StackState.initial,StackState.put,Activation.slot,Call.rsp,word] at w8 w16 w24 w32 w40 w48
  simp only [show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl,
    show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
    show BitVec.ofNat 64 24 = (24 : BitVec 64) from rfl,
    show BitVec.ofNat 64 32 = (32 : BitVec 64) from rfl,
    show BitVec.ofNat 64 40 = (40 : BitVec 64) from rfl,
    show BitVec.ofNat 64 48 = (48 : BitVec 64) from rfl] at w8 w16 w24 w32 w40 w48
  have dim : c.n = 4096 ∨ c.n = 11008 := p.memory.dimension
  have arg := p.lengthArg
  change BitVec.setWidth 32 (Value.get 64 c.call.args[2]) = _ at arg
  have upper : cwdSpec (BitVec.ofNat 32 c.n) = 0 := by rcases dim with h|h <;> rw [h] <;> decide
  have run : ∃ w, (atBlock 0 (b0 π) c.call.args c.call.mem).blockStep img =
      .next (atBlock 1 (b1 π) w (pushed p).mem) ∧ PushedRegs c w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b0_eval]
    simp only [w8,w16,w24,w32,w40,w48,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,arg,upper]
    refine ⟨?_,?advance,?_⟩
    case advance => rfl
    refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
    change BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 c.n)) = _
    rcases dim with h|h <;> rw [h] <;> rfl
  obtain ⟨w,move,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 0).length ≤ 9), rest⟩

private structure CountRegs (c : Activation) (w : Regs) : Prop where
  sp : word w 4 = c.buffers.sp
  size : word w 1 = 64
  data : word w 13 = c.buffers.input
  desc : word w 7 = c.buffers.descriptor
  controls : savedControls w = savedControls c.call.args

private theorem divide (entryGS : π.pc code 10 + 6 + (π.rel32 code 0).signExtend 64 = groupSize π)
    (v : Regs) (r : PushedRegs c v) :
    ∃ w, StepsLe img 8 (atBlock 1 (b1 π) v (pushed p).mem) (atBlock 2 (b2 π) w (prepared p).mem) ∧
      CountRegs c w := by
  have read := (pushed p).frame.readable p.memory.gsRead
  have val := (pushed p).gs p
  rw [← entryGS] at read val
  have lo := r.count
  have hi := r.high
  change BitVec.setWidth 32 (Value.get 64 v[0]) = _ at lo
  change BitVec.setWidth 32 (Value.get 64 v[2]) = _ at hi
  have dim : c.n = 4096 ∨ c.n = 11008 := p.memory.dimension
  let dividend := (0 : BitVec 32) ++ BitVec.ofNat 32 c.n
  let quo := BitVec.ofNat 32 (c.n/64)
  have ok : IdivDefined dividend (64 : BitVec 32) := by dsimp [dividend]; rcases dim with h|h <;> rw [h] <;> decide
  have div : (idivResult dividend (64 : BitVec 32)).1 = quo := by dsimp [dividend,quo]; rcases dim with h|h <;> rw [h] <;> decide
  have z : ((testFlags (quo &&& quo)).ZF.getD false || ((testFlags (quo &&& quo)).SF.getD false !=
      (testFlags (quo &&& quo)).OF.getD false)) = false := by dsimp [quo]; rcases dim with h|h <;> rw [h] <;> decide
  have bound : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 quo - 1)) = BitVec.ofNat 64 (c.n/64-1) := by
    dsimp [quo]; rcases dim with h|h <;> rw [h] <;> decide
  have addr60 : Value.get 64 v[4]-12 = c.slot 60 := by change word v 4-12 = _; rw [r.sp]; unfold Activation.slot; bv_omega
  have addr72 : Value.get 64 v[4]-24 = c.slot 72 := by change word v 4-24 = _; rw [r.sp]; unfold Activation.slot; bv_omega
  have w60 := (pushed p).frame.writable (p.slotW (d := 60) (k := 4) (by decide) (by decide))
  have w72 := (countSlot p).frame.writable (p.slotW (d := 72) (k := 8) (by decide) (by decide))
  dsimp only [countSlot,StackState.put] at w72
  dsimp only [dividend] at ok div
  dsimp only [quo] at z bound div
  have run : ∃ w, (atBlock 1 (b1 π) v (pushed p).mem).blockStep img =
      .next (atBlock 2 (b2 π) w (prepared p).mem) ∧ CountRegs c w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b1_eval]
    simp only [read,val,lo,hi,ok,div,z,bound,addr60,addr72,w60,w72,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?advance,?_⟩
    case advance => rfl
    exact ⟨rfl,rfl,r.data,r.desc,r.controls⟩
  obtain ⟨w,move,rest⟩ := run
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 1).length ≤ 8),rest⟩

private theorem firstGroup (v : Regs) (h : CountRegs c v) :
    ∃ w, StepsLe img 7 (atBlock 2 (b2 π) v (prepared p).mem) (atBlock 4 (b4 π) w (prepared p).mem) ∧
      GroupRegs c.buffers 0 w ∧ word w 1 = 64 ∧ word w 9 = 0 ∧ savedControls w = savedControls c.call.args := by
  have gs := h.size
  change Value.get 64 v[1] = 64 at gs
  have run : ∃ u, (atBlock 2 (b2 π) v (prepared p).mem).blockStep img =
      .next (atBlock 3 (b3 π) u (prepared p).mem) ∧ GroupRegs c.buffers 0 u ∧
      word u 1 = 64 ∧ word u 9 = 0 ∧ savedControls u = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b2_eval]
    simp only [gs]
    refine ⟨?_,?advance,?_,?_,?_,?_⟩
    case advance =>
      have branch : ((testFlags ((64 : BitVec 32) &&& 64)).ZF.getD false ||
        ((testFlags ((64 : BitVec 32) &&& 64)).SF.getD false != (testFlags ((64 : BitVec 32) &&& 64)).OF.getD false)) = false := by decide
      simp only [show BitVec.setWidth 32 (64 : BitVec 64) = 64 from rfl,branch,Bool.false_eq_true,↓reduceIte,
        Thread.transfer_jump_local,Thread.enter_of_func lookup]
      rfl
    · exact ⟨h.sp,rfl,rfl,h.data,h.desc⟩
    · exact gs
    · rfl
    · exact h.controls
  obtain ⟨u,init,reg,sz,off,ctrl⟩ := run
  have align : ∃ w, (atBlock 3 (b3 π) u (prepared p).mem).blockStep img =
      .next (atBlock 4 (b4 π) w (prepared p).mem) ∧ GroupRegs c.buffers 0 w ∧
      word w 1 = 64 ∧ word w 9 = 0 ∧ savedControls w = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b3_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?advance,?_,?_,?_,?_⟩
    case advance => rfl
    · exact ⟨reg.sp,reg.group,reg.group64,reg.input,reg.desc⟩
    · exact sz
    · exact off
    · exact ctrl
  obtain ⟨w,next,rest⟩ := align
  exact ⟨w,(StepsLe.blockAt lookup init (by decide : max 1 (counts 2).length ≤ 6)).trans
    (StepsLe.blockAt lookup next (by decide : max 1 (counts 3).length ≤ 1)),rest⟩

theorem enterGroups (entryGS : π.pc code 10 + 6 + (π.rel32 code 0).signExtend 64 = groupSize π) :
    ∃ w, StepsLe img 24 (atBlock 0 (b0 π) c.call.args c.call.mem) (atBlock 4 (b4 π) w (prepared p).mem) ∧
      GroupRegs c.buffers 0 w ∧ word w 1 = 64 ∧ word w 9 = 0 ∧ savedControls w = savedControls c.call.args := by
  obtain ⟨a,save,ar⟩ := saveRegs lookup p
  obtain ⟨b,div,br⟩ := divide lookup p entryGS a ar
  obtain ⟨w,init,rest⟩ := firstGroup lookup p b br
  exact ⟨w,(save.trans div).trans init,rest⟩

end ProvableZdr.Llama2c.Compute.Quantize
