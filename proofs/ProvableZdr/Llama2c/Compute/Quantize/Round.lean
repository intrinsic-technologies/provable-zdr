import ProvableZdr.Llama2c.Compute.Quantize.Index
import ProvableZdr.Llama2c.Img.Evals17

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize

set_option maxRecDepth 16000

private theorem callOffset (sp : BitVec 64) : sp-12 + BitVec.ofNat 64 4 = sp-8 := by bv_omega
private theorem scaleOffset (sp : BitVec 64) : sp-12 + BitVec.ofNat 64 20 = sp+8 := by bv_omega

private def returnMem (m : KernelData) (b : Buffers) (pc : BitVec 64) := memStore m (b.sp-8) pc

variable {img : Image KernelData} {π : Placement} {m₀ m : KernelData} {b : Buffers}
variable (lookup : img.func "quantize" = some (ir π)) (p : MemoryPre img.code π m₀ b)
include lookup p

private theorem site {g i : Nat} (v : Regs) (h : GroupRegs b g v) (gs : word v 1 = 64)
    (ctr : word v 15 = BitVec.ofNat 64 i) (gBound : g < b.count/64) (iBound : i < 64)
    (mx : MxcsrMasked v) (mem : BodyMem b m₀ m) :
    ∃ args, (atBlock 7 (b7 π) v m).blockStep img =
      .ofOption (Thread.enterFn img "roundf" args (returnMem m b (π.pc code 53))
        [.call "quantize" 8 (some ⟨64,π.pc code 53⟩)]) ∧
      word args 4 = b.sp-8 ∧ word args 3 = BitVec.ofNat 64 (64*g+i) ∧
      word args 15 = BitVec.ofNat 64 (i+1) ∧ word args 5 = word v 5 ∧ word args 12 = word v 12 ∧
      word args 13 = word v 13 ∧ word args 14 = word v 14 ∧ savedControls args = savedControls v := by
  have dim := p.dimension
  have idx := dataIndex_eq h gs ctr (by rcases dim with d|d <;> omega) iBound
  have fit : Forward.Fits (4*(64*g+i)) 4 (4*b.count) := ⟨by decide,by omega⟩
  have inp : Readable m (Value.get 64 v[13] + (dataIndex v <<< 2)) 4 := by
    change Readable m (word v 13 + (dataIndex v <<< 2)) 4
    rw [h.input,idx,BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 4 (64*g+i)] at *
    rw [show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 from rfl]
    exact mem.readable (by simpa only [BitVec.ofNat_mul] using fit.read p.input)
  have scale := p.stackR mem (show Forward.Fits 20 4 28 from ⟨by decide,by decide⟩)
  rw [scaleOffset,← h.sp] at scale
  have writable := p.stackW mem (show Forward.Fits 4 8 28 from ⟨by decide,by decide⟩)
  rw [callOffset,← h.sp] at writable
  change Readable m (Value.get 64 v[4]+8) 4 at scale
  change Writable img.code m (Value.get 64 v[4]-8) 8 at writable
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  unfold dataIndex word at inp
  unfold atBlock
  rw [Thread.blockStep_enter lookup,b7_eval]
  extract_lets
  simp only [inp,scale,writable,mx,↓reduceIte,Thread.transfer_call_fn]
  refine ⟨?_, ?move, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case move =>
    unfold returnMem
    rw [← h.sp]
    rfl
  · exact congrArg (· - 8) h.sp
  · exact idx
  · change BitVec.setWidth 64 (BitVec.setWidth 32 (word v 15) + 1) = _
    rw [ctr]; exact nextCounter iBound
  all_goals first | rfl | scalar_controls v

/-- The roundf call for a single quantized byte, including the hardware return address and
the callee's four-byte scratch write. The scaled FP result remains opaque. -/
theorem roundElement (round : img.func "roundf" = some (Img.Fn.roundf.ir (Musl.Libm.placement π.sym "roundf")))
    {g i : Nat} (v : Regs) (h : GroupRegs b g v) (gs : word v 1 = 64)
    (ctr : word v 15 = BitVec.ofNat 64 i) (gBound : g < b.count/64) (iBound : i < 64)
    (mx : MxcsrMasked v) (mem : BodyMem b m₀ m) :
    ∃ w m', StepsLe img 39 (atBlock 7 (b7 π) v m) (atBlock 8 (b8 π) w m') ∧
      BodyMem b m₀ m' ∧ GroupRegs b g w ∧ word w 3 = BitVec.ofNat 64 (64*g+i) ∧
      word w 15 = BitVec.ofNat 64 (i+1) ∧ savedControls w = savedControls v := by
  obtain ⟨args, call, sp, bx, counter, bp, r12, r13, r14, masks⟩ := site lookup p v h gs ctr gBound iBound mx mem
  let pc := π.pc code 53
  let pushed := returnMem m b pc
  let child : Call := ⟨args,pushed⟩
  have retR := p.stackR mem (show Forward.Fits 4 8 28 from ⟨by decide,by decide⟩)
  have retW := p.stackW mem (show Forward.Fits 4 8 28 from ⟨by decide,by decide⟩)
  rw [callOffset] at retR retW
  have localFrame : KeptBytes m pushed [(b.sp-8,8)] := KeptBytes.store m (b.sp-8) pc
  have full : BodyMem b m₀ pushed :=
    p.extendStack mem (show Forward.Fits 4 8 28 from ⟨by decide,by decide⟩) (by simpa only [callOffset] using localFrame)
  have argSp : child.rsp = b.sp-8 := sp
  have scratch : Musl.Libm.Scratch.address child 4 = b.sp-12 := by unfold Musl.Libm.Scratch.address; rw [argSp]; bv_omega
  have ret : child.ret = pc := by
    unfold Call.ret; rw [argSp]
    exact memLoad_memStore_kernel img.code m (b.sp-8) (by decide) (by decide) pc retW
  have scratchW : Writable img.code pushed (b.sp-12) 4 :=
    (by simpa using p.stackW full (show Forward.Fits 0 4 28 from ⟨by decide,by decide⟩))
  have apart : Apart pushed (b.sp-8) 8 (b.sp-12) 4 := by
    apply (p.injective.of_space full.space).apart (localFrame.readable retR).1 scratchW.1
    apply Or.inr
    have lo := p.stackLo
    rw [show (b.sp-12).toNat = b.sp.toNat-12 from rsp_sub_toNat (k := 12) lo,
        show (b.sp-8).toNat = b.sp.toNat-8 from rsp_sub_toNat (k := 8) (by omega)]
    omega
  have pre : (Musl.Libm.Scratch.spec img.code (Musl.Libm.Roundf.Reads (Musl.Libm.placement π.sym "roundf")) 4).pre child args pushed := by
    refine ⟨⟨rfl,rfl⟩,⟨⟨argSp ▸ localFrame.readable retR, ret ▸ p.continuation⟩,
      MxcsrMasked.of_saved masks mx,p.roundingNow full,scratch ▸ scratchW,?_⟩⟩
    rw [argSp,scratch]
    exact apart
  obtain ⟨o, ⟨abi,frame,_⟩, resume⟩ := StepsLe.call (Musl.Libm.Roundf.within round) lookup call pre
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have enterNext : Thread.enter img "quantize" 8 o.values o.store [] = some (atBlock 8 (b8 π) o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have after : BodyMem b m₀ o.store := p.extendStack full (show Forward.Fits 0 4 28 from ⟨by decide,by decide⟩)
    (by
      change KeptBytes pushed o.store [(b.sp-12+(0 : BitVec 64),4)]
      rw [show b.sp-12+(0 : BitVec 64) = b.sp-12 by bv_omega]
      rwa [scratch] at frame)
  obtain ⟨a3,a5,a12,a13,a14,a15,ctrl⟩ := abi.2.2
  refine ⟨o.values,o.store,resume _ accept enterNext, after, ⟨?_,a5.trans (bp.trans h.group),
    a12.trans (r12.trans h.group64),a13.trans (r13.trans h.input),a14.trans (r14.trans h.desc)⟩,
    a3.trans bx,a15.trans counter,ctrl.trans masks⟩
  rw [abi.2.1,argSp]; bv_omega

end ProvableZdr.Llama2c.Compute.Quantize
