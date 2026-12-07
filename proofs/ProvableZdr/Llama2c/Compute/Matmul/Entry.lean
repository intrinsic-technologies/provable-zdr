import ProvableZdr.Llama2c.Compute.Matmul.Prepared
import ProvableZdr.Llama2c.Compute.Matmul.Rows
import ProvableZdr.Llama2c.Img.Evals36

namespace ProvableZdr.Llama2c.Compute.Matmul
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.matmul
open Dot (atBlock)
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} {c : Activation}
variable (lookup : img.func "matmul" = some (ir π)) (p : Pre img.code π c)
include lookup p

private structure PushedRegs (c : Activation) (v : Regs) : Prop where
  sp : word v 4 = c.buffers.sp
  rows : word v 0 = BitVec.ofNat 64 c.f.rows
  cols : (word v 1).setWidth 32 = BitVec.ofNat 32 c.f.cols
  dst : word v 7 = c.out
  ctrl : savedControls v = savedControls c.call.args

private theorem push :
    ∃ w, StepsLe img 11 (atBlock 0 (b0 π) c.call.args c.call.mem) (atBlock 1 (b1 π) w (descs p).mem) ∧
      PushedRegs c w := by
  have w8 := p.slotW (d := 8) (k := 8) (by decide) (by decide)
  have w16 := (s15 p).frame.writable (p.slotW (d := 16) (k := 8) (by decide) (by decide))
  have w24 := (s14 p).frame.writable (p.slotW (d := 24) (k := 8) (by decide) (by decide))
  have w32 := (s13 p).frame.writable (p.slotW (d := 32) (k := 8) (by decide) (by decide))
  have w40 := (s12 p).frame.writable (p.slotW (d := 40) (k := 8) (by decide) (by decide))
  have w48 := (sbp p).frame.writable (p.slotW (d := 48) (k := 8) (by decide) (by decide))
  have w112 := (pushed p).frame.writable (p.slotW (d := 112) (k := 8) (by decide) (by decide))
  have w104 := (inputSlot p).frame.writable (p.slotW (d := 104) (k := 8) (by decide) (by decide))
  dsimp only [inputSlot,pushed,sbp,s12,s13,s14,s15,StackState.initial,StackState.put,Activation.buffers,
    Activation.slot,Call.rsp,word] at w8 w16 w24 w32 w40 w48 w112 w104
  simp only [show BitVec.ofNat 64 8 = (8 : BitVec 64) from rfl,show BitVec.ofNat 64 16 = (16 : BitVec 64) from rfl,
    show BitVec.ofNat 64 24 = (24 : BitVec 64) from rfl,show BitVec.ofNat 64 32 = (32 : BitVec 64) from rfl,
    show BitVec.ofNat 64 40 = (40 : BitVec 64) from rfl,show BitVec.ofNat 64 48 = (48 : BitVec 64) from rfl,
    show BitVec.ofNat 64 112 = (112 : BitVec 64) from rfl,show BitVec.ofNat 64 104 = (104 : BitVec 64) from rfl]
    at w8 w16 w24 w32 w40 w48 w112 w104
  have realSlot (x : BitVec 64) : x-48-56 = x-104 := by bv_omega
  have maxRows := rowLimit c.f
  have count : (Value.get 64 c.call.args[8]).setWidth 32 = BitVec.ofNat 32 c.f.rows := p.rows
  have sext := signExtendIndex (by omega : c.f.rows < 2^31)
  have test (f : Forward.Weight) :
      let flags := testFlags ((BitVec.ofNat 32 f.rows) &&& BitVec.ofNat 32 f.rows)
      (flags.ZF.getD false || (flags.SF.getD false != flags.OF.getD false)) = false := by cases f <;> decide
  obtain ⟨w,move,regs⟩ : ∃ w, (atBlock 0 (b0 π) c.call.args c.call.mem).blockStep img =
      .next (atBlock 1 (b1 π) w (descs p).mem) ∧ PushedRegs c w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b0_eval]
    simp only [realSlot,w8,w16,w24,w32,w40,w48,w112,w104,count,sext,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),
      test c.f,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    exact ⟨rfl,rfl,p.cols,rfl,rfl⟩
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 0).length ≤ 11),regs⟩

private structure SetupRegs (c : Activation) (v : Regs) : Prop where
  sp : word v 4 = c.buffers.sp
  remaining : (word v 0).setWidth 32 = BitVec.ofNat 32 (c.f.cols-64)
  dest : word v 1 = c.out
  gs : word v 6 = 64
  first : word v 9 = 0
  stride : word v 10 = BitVec.ofNat 64 c.f.cols
  ending : word v 11 = outputAt c.out c.f.rows
  ctrl : savedControls v = savedControls c.call.args

private theorem setup (v : Regs) (h : PushedRegs c v) :
    ∃ w, StepsLe img 12 (atBlock 1 (b1 π) v (descs p).mem) (atBlock 2 (b2 π) w (cutoffSlot p).mem) ∧
      SetupRegs c w := by
  have gs := (descs p).gsValue p
  have gsRead := (descs p).frame.readable p.gsR
  unfold groupSize at gs gsRead
  have l96 : Value.get 64 v[4]-48 = c.slot 96 := by change word v 4-48 = _; rw [h.sp]; exact c.innerSlot 48
  have l92 : Value.get 64 v[4]-44 = c.slot 92 := by change word v 4-44 = _; rw [h.sp]; exact c.innerSlot 44
  have w96 := (descs p).frame.writable (p.slotW (d := 96) (k := 4) (by decide) (by decide))
  have w92 := (limitSlot p).frame.writable (p.slotW (d := 92) (k := 4) (by decide) (by decide))
  dsimp only [limitSlot,StackState.put] at w92
  have cols : (Value.get 64 v[1]).setWidth 32 = BitVec.ofNat 32 c.f.cols := h.cols
  have rows : Value.get 64 v[0] = BitVec.ofNat 64 c.f.rows := h.rows
  have out : Value.get 64 v[7] = c.out := h.dst
  have dim := shape c.f
  have diff : BitVec.ofNat 32 c.f.cols-64 = BitVec.ofNat 32 (c.f.cols-64) := by rcases dim with h|h <;> rw [h] <;> rfl
  have ext := signExtendIndex (by rcases dim with h|h <;> rw [h] <;> decide : c.f.cols < 2^31)
  obtain ⟨w,move,regs⟩ : ∃ w, (atBlock 1 (b1 π) v (descs p).mem).blockStep img =
      .next (atBlock 2 (b2 π) w (cutoffSlot p).mem) ∧ SetupRegs c w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b1_eval]
    dsimp only
    simp only [l96,l92,gsRead,gs,cols,rows,out,diff,ext,scalarOffset,w96,w92,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨_,rfl,⟨h.sp,?_,rfl,rfl,rfl,rfl,rfl,h.ctrl⟩⟩
    change ((BitVec.ofNat 32 (c.f.cols-64)).setWidth 64).setWidth 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 1).length ≤ 12),regs⟩

private theorem ready (v : Regs) (h : SetupRegs c v) :
    ∃ w, StepsLe img 2 (atBlock 2 (b2 π) v (cutoffSlot p).mem) (atBlock 5 (b5 π) w (cutoffSlot p).mem) ∧
      SetupRegs c w := by
  have val : (Value.get 64 v[0]).setWidth 32 = _ := h.remaining
  have test (f : Forward.Weight) :
      let x := BitVec.ofNat 32 (f.cols-64)
      (!(testFlags (x &&& x)).SF.getD false) = true := by cases f <;> decide
  obtain ⟨w,move,regs⟩ : ∃ w, (atBlock 2 (b2 π) v (cutoffSlot p).mem).blockStep img =
      .next (atBlock 5 (b5 π) w (cutoffSlot p).mem) ∧ SetupRegs c w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b2_eval]
    simp only [val,test c.f,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨h.sp,h.remaining,h.dest,h.gs,h.first,h.stride,h.ending,h.ctrl⟩⟩
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 2).length ≤ 2),regs⟩

private theorem arrange (v : Regs) (h : SetupRegs c v) :
    ∃ w, StepsLe img 14 (atBlock 5 (b5 π) v (cutoffSlot p).mem) (atBlock 6 (b6 π) w (prepared p).mem) ∧
      RowRegs c.buffers c.out 0 w ∧ savedControls w = savedControls c.call.args := by
  let s := cutoffSlot p
  let e := endSlot p
  let t := strideSlot p
  have inp : memLoad t.mem (c.slot 112) 64 = c.buffers.inputDesc := by
    simp (disch := decide) only [t,strideSlot,endSlot,cutoffSlot,limitSlot,descs,inputSlot,
      StackState.getOther,StackState.getOwn]
  have wt : memLoad s.mem (c.slot 104) 64 = c.buffers.weightDesc := by
    simp (disch := decide) only [s,cutoffSlot,limitSlot,descs,StackState.getOther,StackState.getOwn]
  have inputData := ((t.desc p p.inputDesc p.inputApart).2).trans p.inputScale
  have weightData := ((t.desc p p.weightDesc p.weightApart).2).trans p.weightScale
  have fit : Forward.Fits 8 8 16 := ⟨by decide,by decide⟩
  have rI : Readable t.mem (c.buffers.inputDesc+8) 8 := t.frame.readable (fit.read p.inputDesc)
  have rW : Readable t.mem (c.buffers.weightDesc+8) 8 := t.frame.readable (fit.read p.weightDesc)
  have r104 := s.frame.readable (p.slotR (d := 104) (k := 8) (by decide) (by decide))
  have r112 := t.frame.readable (p.slotR (d := 112) (k := 8) (by decide) (by decide))
  have w72 := s.frame.writable (p.slotW (d := 72) (k := 8) (by decide) (by decide))
  have w64 := e.frame.writable (p.slotW (d := 64) (k := 8) (by decide) (by decide))
  have w120 := t.frame.writable (p.slotW (d := 120) (k := 8) (by decide) (by decide))
  have addr (off dest : Nat) (sum : 48+off=dest) : Value.get 64 v[4]-BitVec.ofNat 64 off = c.slot dest := by
    change word v 4-_ = _; rw [h.sp,←sum,c.innerSlot]
  have endReg : Value.get 64 v[11] = outputAt c.out c.f.rows := h.ending
  have strideReg : Value.get 64 v[10] = BitVec.ofNat 64 c.f.cols := h.stride
  have gs : Value.get 64 v[6] = 64 := h.gs
  have mem1 : memStore (cutoffSlot p).mem (c.slot 72) (outputAt c.out c.f.rows) = e.mem := rfl
  have mem2 : memStore e.mem (c.slot 64) (BitVec.ofNat 64 c.f.cols) = t.mem := rfl
  obtain ⟨w,move,regs⟩ : ∃ w, (atBlock 5 (b5 π) v (cutoffSlot p).mem).blockStep img =
      .next (atBlock 6 (b6 π) w (prepared p).mem) ∧ RowRegs c.buffers c.out 0 w ∧ savedControls w = savedControls c.call.args := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b5_eval]
    dsimp only
    simp only [show Value.get 64 v[4]-56 = c.slot 104 from addr 56 104 rfl,
      show Value.get 64 v[4]-24 = c.slot 72 from addr 24 72 rfl,
      show Value.get 64 v[4]-16 = c.slot 64 from addr 16 64 rfl,
      show Value.get 64 v[4]-64 = c.slot 112 from addr 64 112 rfl,
      show Value.get 64 v[4]-72 = c.slot 120 from addr 72 120 rfl,
      endReg,strideReg,gs,mem1,mem2,show Readable (cutoffSlot p).mem (c.slot 104) 8 from r104,r112,
      show Writable img.code (cutoffSlot p).mem (c.slot 72) 8 from w72,w64,w120,
      show memLoad (cutoffSlot p).mem (c.slot 104) 64 = _ from wt,inp,rI,rW,
      show memLoad t.mem (c.buffers.inputDesc+8) 64 = _ from inputData,
      show memLoad t.mem (c.buffers.weightDesc+8) 64 = _ from weightData,↓reduceIte,
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    refine ⟨⟨h.sp,h.gs,rfl,rfl,rfl,?_,?_⟩,h.ctrl⟩
    · change word v 1 = outputAt c.out 0
      simpa [outputAt] using h.dest
    · change word v 9 = BitVec.ofNat 64 (0*c.buffers.f.cols)
      simpa using h.first
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 5).length ≤ 14),regs⟩

theorem enterRows :
    ∃ w, StepsLe img 39 (atBlock 0 (b0 π) c.call.args c.call.mem) (atBlock 6 (b6 π) w (prepared p).mem) ∧
      RowRegs c.buffers c.out 0 w ∧ savedControls w = savedControls c.call.args := by
  obtain ⟨a,s1,r1⟩ := push lookup p
  obtain ⟨d,s2,r2⟩ := setup lookup p a r1
  obtain ⟨y,s3,r3⟩ := ready lookup p d r2
  obtain ⟨z,s4,r4,c4⟩ := arrange lookup p y r3
  exact ⟨z,((s1.trans s2).trans s3).trans s4,r4,c4⟩

end ProvableZdr.Llama2c.Compute.Matmul
