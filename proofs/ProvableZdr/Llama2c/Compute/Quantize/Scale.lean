import ProvableZdr.Llama2c.Compute.Quantize.Index
import ProvableZdr.Llama2c.Compute.Quantize.Max

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize
set_option maxRecDepth 16000

structure Constants (π : Placement) (m : KernelData) : Prop where
  mask : Readable m (Max.maskAddr π) 16
  aligned : HMod.hMod (Max.maskAddr π).toNat (16 : Nat) = 0
  divisor : Readable m (π.pc code 41 + 8 + (π.rel32 code 2).signExtend 64) 4

theorem GroupRegs.kept {b g v w} (r : GroupRegs b g v) (keep : Keep v w) : GroupRegs b g w :=
  ⟨(congrArg (Value.get 64) keep.2.1).trans r.sp,(congrArg (Value.get 64) keep.2.2.1).trans r.group,
   (congrArg (Value.get 64) keep.2.2.2.1).trans r.group64,(congrArg (Value.get 64) keep.2.2.2.2.1).trans r.input,
   (congrArg (Value.get 64) keep.2.2.2.2.2.1).trans r.desc⟩

variable {img : Image KernelData} {π : Placement} {m₀ m : KernelData} {b : Buffers}
variable (lookup : img.func "quantize" = some (ir π)) (p : MemoryPre img.code π m₀ b)
include lookup p

private theorem setup {g : Nat} (v : Regs) (h : GroupRegs b g v) (gs : word v 1 = 64)
    (gb : g < b.count/64) :
    let base := b.input+BitVec.ofNat 64 (256*g)
    ∃ w, StepsLe img 9 (atBlock 4 (b4 π) v m) (Max.scan π w m) ∧
      word w 0 = base ∧ word w 2 = base+256 ∧ (Keep v w ∧ w[1]=v[1] ∧ w[9]=v[9]) := by
  dsimp only
  have dim := p.dimension
  have small : 64*g < 2^31 := by rcases dim with d|d <;> omega
  let raw := BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[1]) * BitVec.setWidth 32 (Value.get 64 v[12]))
  have ix : raw = BitVec.ofNat 64 (64*g) := by
    change BitVec.signExtend 64 (BitVec.setWidth 32 (word v 1) * BitVec.setWidth 32 (word v 12)) = _
    rw [h.group64,gs,BitVec.setWidth_ofNat_of_le (by decide)]
    change BitVec.signExtend 64 (BitVec.ofNat 32 64 * BitVec.ofNat 32 g) = _
    rw [← BitVec.ofNat_mul,BitVec.signExtend_eq_setWidth_of_msb_false (positive32 small),
      BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)]
  have shift : raw <<< 2 = BitVec.ofNat 64 (256*g) := by
    rw [ix,BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_mul,show 64*g*4 = 256*g by omega]
  have sz : BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[1])) = 64 := by
    change BitVec.signExtend 64 (BitVec.setWidth 32 (word v 1)) = _
    rw [gs]; rfl
  have final : Value.get 64 v[13] + ((raw + BitVec.signExtend 64 (BitVec.setWidth 32 (Value.get 64 v[1]))) <<< 2) =
      b.input+BitVec.ofNat 64 (256*g)+256 := by
    have bump (a x : BitVec 64) : a + ((x+64) <<< 2) = a+(x <<< 2)+256 := by
      simp only [BitVec.shiftLeft_eq_mul_twoPow,BitVec.add_mul,BitVec.add_assoc]
      rfl
    rw [sz,bump,shift]
    change word v 13 + _ + _ = _; rw [h.input]
  have run : ∃ w, (atBlock 4 (b4 π) v m).blockStep img = .next (Max.scan π w m) ∧
      word w 0 = b.input+BitVec.ofNat 64 (256*g) ∧ word w 2 = b.input+BitVec.ofNat 64 (256*g)+256 ∧
      (Keep v w ∧ w[1]=v[1] ∧ w[9]=v[9]) := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b4_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?advance,?_,?_,?_⟩
    case advance => rfl
    · change word v 13 + (raw <<< 2) = _; rw [h.input,shift]
    · exact final
    · exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨w,move,left,right,keep⟩ := run
  exact ⟨w,StepsLe.blockAt lookup move (by decide : max 1 (counts 4).length ≤ 9),left,right,keep⟩

private theorem storeScale {g : Nat} (v : Regs) (h : GroupRegs b g v)
    (ix : word v 9 = BitVec.ofNat 64 (4*g)) (gBound : g < b.count/64)
    (mx : MxcsrMasked v) (mem : BodyMem b m₀ m) (constants : Constants π m₀) :
    ∃ w m', StepsLe img 6 (Max.scale π v m) (atBlock 7 (b7 π) w m') ∧ BodyMem b m₀ m' ∧
      GroupRegs b g w ∧ word w 1 = word v 1 ∧ word w 15 = 0 ∧ savedControls w = savedControls v := by
  let x := movsStoreSpec 32 (divsSpec 32 (Value.get 32 v[39]) (Value.get 128 v[24])
    (memLoad m (π.pc code 41 + 8 + (π.rel32 code 2).signExtend 64) 32))
  let stack := Value.get 64 v[4]+8
  let stored := memStore m stack x
  let dst := memLoad m (Value.get 64 v[14]+8) 64 + Value.get 64 v[9]
  let finalMem := memStore stored dst x
  have addr : dst = b.scales+BitVec.ofNat 64 (4*g) := by
    change memLoad m (word v 14+8) 64 + word v 9 = _; rw [h.desc,p.scalesValue mem,ix]
  have slot : b.sp-12+BitVec.ofNat 64 20 = stack := by change _ = word v 4+8; rw [h.sp]; bv_omega
  have fit : Forward.Fits 20 4 28 := ⟨by decide,by decide⟩
  have wrote : BodyMem b m₀ stored := p.extendStack mem fit (by rw [slot]; exact KeptBytes.store ..)
  have finalFrame : BodyMem b m₀ finalMem := p.extendScale wrote gBound (by rw [← addr]; exact KeptBytes.store ..)
  have desc : Readable m (Value.get 64 v[14]+8) 8 := by
    change Readable m (word v 14+8) 8; rw [h.desc]
    exact p.descriptorRead (show Forward.Fits 8 8 16 from ⟨by decide,by decide⟩) mem
  have scaleWritable : Writable img.code stored dst 4 := by
    rw [addr]; exact wrote.writable ((show Forward.Fits (4*g) 4 (4*(b.count/64)) from ⟨by decide,by omega⟩).write p.scales)
  have stackWritable := p.stackW mem fit
  rw [slot] at stackWritable
  have divR := mem.readable constants.divisor
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  dsimp only [stored,x,stack,dst] at scaleWritable
  dsimp only [stack] at stackWritable
  have run : ∃ w, (Max.scale π v m).blockStep img = .next (atBlock 7 (b7 π) w finalMem) ∧
      GroupRegs b g w ∧ word w 1 = word v 1 ∧ word w 15 = 0 ∧ savedControls w = savedControls v := by
    unfold Max.scale
    rw [Thread.blockStep_enter lookup,b6_eval]
    simp only [desc,mx,divR,stackWritable,scaleWritable,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?advance,?_,?_,?_,?_⟩
    case advance => rfl
    · exact ⟨h.sp,h.group,h.group64,h.input,h.desc⟩
    · rfl
    · rfl
    · exact savedControls_mxOr rfl rfl
  obtain ⟨w,move,rest⟩ := run
  exact ⟨w,finalMem,StepsLe.blockAt lookup move (by decide : max 1 (counts 6).length ≤ 6),finalFrame,rest⟩

/-- The two scale stores after the maximum scan write four bytes to the stack and four bytes
to the scale array for this group. -/
theorem scaleGroup {g : Nat} (v : Regs) (h : GroupRegs b g v) (gs : word v 1 = 64)
    (ix : word v 9 = BitVec.ofNat 64 (4*g)) (gb : g < b.count/64) (mx : MxcsrMasked v)
    (mem : BodyMem b m₀ m) (constants : Constants π m₀) :
    ∃ w m', StepsLe img 463 (atBlock 4 (b4 π) v m) (atBlock 7 (b7 π) w m') ∧ BodyMem b m₀ m' ∧
      GroupRegs b g w ∧ word w 1 = 64 ∧ word w 15 = 0 ∧ savedControls w = savedControls v := by
  obtain ⟨u,start,left,right,keep₁⟩ := setup (m := m) lookup p v h gs gb
  have range : Forward.Fits (256*g) 256 (4*b.count) := ⟨by decide,by omega⟩
  obtain ⟨z,_,keep₂,scan⟩ := Max.group lookup u _ left right (mem.readable (range.read p.input))
    (mem.readable constants.mask) constants.aligned (MxcsrMasked.of_saved keep₁.1.2.2.2.2.2.2.2 mx)
  have kept := keep₁.1.trans keep₂.saved
  obtain ⟨w,m',store,frame,regs,sz,first,ctrl⟩ := storeScale lookup p z (h.kept kept)
    ((congrArg (Value.get 64) (keep₂.scaleOffset.trans keep₁.2.2)).trans ix) gb (MxcsrMasked.of_saved kept.2.2.2.2.2.2.2 mx) mem constants
  exact ⟨w,m',(start.trans scan).trans store,frame,regs,sz.trans ((congrArg (Value.get 64) (keep₂.groupSize.trans keep₁.2.1)).trans gs),
    first,ctrl.trans kept.2.2.2.2.2.2.2⟩

end ProvableZdr.Llama2c.Compute.Quantize
