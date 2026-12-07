import ProvableZdr.Llama2c.Compute.Quantize.Index
import ProvableZdr.Llama2c.Img.Evals18

namespace ProvableZdr.Llama2c.Compute.Quantize
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.quantize
set_option maxRecDepth 16000

variable {img : Image KernelData} {π : Placement} {m₀ m : KernelData} {b : Buffers}
variable (lookup : img.func "quantize" = some (ir π)) (p : MemoryPre img.code π m₀ b)
include lookup p

/-- After roundf, store exactly one quantized byte, reload the group size, and choose
the next quantization iteration or the group exit. -/
theorem storeElement {g i : Nat} (v : Regs) (h : GroupRegs b g v)
    (index : word v 3 = BitVec.ofNat 64 (64*g+i)) (counter : word v 15 = BitVec.ofNat 64 (i+1))
    (gBound : g < b.count/64) (iBound : i < 64) (mx : MxcsrMasked v) (mem : BodyMem b m₀ m) :
    ∃ w m', StepsLe img 6 (atBlock 8 (b8 π) v m)
      (if i+1 < 64 then atBlock 7 (b7 π) w m' else atBlock 9 (b9 π) w m') ∧
      BodyMem b m₀ m' ∧ GroupRegs b g w ∧ word w 1 = 64 ∧
      word w 15 = BitVec.ofNat 64 (i+1) ∧ savedControls w = savedControls v := by
  let x := BitVec.setWidth 8 (cvtts2siSpec 32 32 (Value.get 32 v[39]) (Value.get 128 v[23]))
  let addr := b.q + BitVec.ofNat 64 (64*g+i)
  let m1 := memStore m addr x
  have inside : 64*g+i < b.count := by omega
  have frame : BodyMem b m₀ m1 := p.extendQ mem inside (KeptBytes.store ..)
  have fit : Forward.Fits (64*g+i) 1 b.count := ⟨by decide,by omega⟩
  have writable : Writable img.code m addr 1 := mem.writable (fit.write p.q)
  have val : memLoad m (Value.get 64 v[14]) 64 = b.q := by
    change memLoad m (word v 14) 64 = b.q
    rw [h.desc]; exact p.qValue mem
  have desc : Readable m (Value.get 64 v[14]) 8 := by
    change Readable m (word v 14) 8
    rw [h.desc]
    exact mem.readable (p.descriptor.sub (by omega) (by omega))
  have address : memLoad m (Value.get 64 v[14]) 64 + Value.get 64 v[3] = addr := by
    change memLoad m (Value.get 64 v[14]) 64 + word v 3 = _
    rw [val,index]
  change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
  have gsR := frame.readable p.gsRead
  have gs := p.gsValue frame
  unfold groupSize at gsR gs
  dsimp only [m1,x] at gsR gs
  have cond := stillInGroup i iBound
  change (!( (cmpSpec (64 : BitVec 32) (BitVec.setWidth 32 (BitVec.ofNat 64 (i+1)))).ZF ||
    ((cmpSpec (64 : BitVec 32) (BitVec.setWidth 32 (BitVec.ofNat 64 (i+1)))).SF !=
     (cmpSpec (64 : BitVec 32) (BitVec.setWidth 32 (BitVec.ofNat 64 (i+1)))).OF))) = _ at cond
  have run : ∃ w, (atBlock 8 (b8 π) v m).blockStep img =
      .next (if i+1 < 64 then atBlock 7 (b7 π) w m1 else atBlock 9 (b9 π) w m1) ∧
      GroupRegs b g w ∧ word w 1 = 64 ∧ word w 15 = BitVec.ofNat 64 (i+1) ∧ savedControls w = savedControls v := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup, b8_eval]
    simp only [address, desc, mx, writable, gsR, gs, ↓reduceIte]
    change Value.get 64 v[15] = _ at counter
    simp only [counter,cond,decide_eq_true_eq]
    by_cases more : i+1 < 64
    all_goals
      first | simp only [ite_eq_left more] | simp only [ite_eq_right more]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_, ?_, ?_⟩
      case advance => rfl
      · exact ⟨h.sp,h.group,h.group64,h.input,h.desc⟩
      · rfl
      · exact counter
      · exact savedControls_mxOr rfl rfl
  obtain ⟨w,advance,rest⟩ := run
  exact ⟨w,m1,StepsLe.blockAt lookup advance (by decide : max 1 (counts 8).length ≤ 6),frame,rest⟩

end ProvableZdr.Llama2c.Compute.Quantize
