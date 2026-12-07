import ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation.Stack

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000

/-- From the start of a rotary pair through both trigonometric calls and their
hardware returns. The two output words and 104 bytes of stack scratch are the frame. -/
theorem runKept (m : KernelData) (v : Regs) {i p : Nat} (pair : i < 2048) (position : p < 512)
    (index : (word v 13).setWidth 32 = BitVec.ofNat 32 (2*i)) (head : (word v 3).setWidth 32 = 128)
    (ctrl : Powf.DefaultControl v) (h : Pair.MemoryPre m (word v 4) p) (st : Stack m (word v 4))
    (output : word v 15 = word v 4+296) :
    ∃ w n, StepsLe Img.image 263 (block 33 (b33 Img.place_forward) v m) (block 35 (b35 Img.place_forward) w n) ∧
      word w 4 = word v 4 ∧ CalleeSavedKept v w ∧ KeptBytes m n (writes (word v 4)) := by
  let sp := word v 4
  let π := Img.place_forward
  let before := memStore m (sp-8) (π.pc code 279)
  let pc := π.pc code 286
  let entry := memStore before (sp-8) pc
  obtain ⟨w,args,incoming,call,small,sin,cos,rsp,saved⟩ := Pair.shortCallKept m v pair position index head ctrl h
  have controls := saved.2.2.2.2.2.2
  let c : Call := ⟨args,entry⟩
  have csp : c.rsp = sp-8 := rsp
  have sins : Musl.Libm.Sincosf.sinOut c = sp+300 := sin
  have coss : Musl.Libm.Sincosf.cosOut c = sp+296 := cos.trans output
  have fr1 : KeptBytes m before (writes sp) := pushed st (KeptBytes.refl ..) _
  have fr2 : KeptBytes m entry (writes sp) := pushed st fr1 pc
  have ret : c.ret = pc := by
    unfold Call.ret
    rw [csp]
    exact memLoad_memStore_kernel Img.image.code before (sp-8) (by decide) (by decide) pc (fr1.writable h.retWrite)
  have returnable : c.Returnable := by
    constructor
    · rw [csp]; exact fr2.readable h.retRead
    rw [ret]; decide +kernel
  have pre : (Musl.Libm.Sincosf.spec Img.image.code trig).pre c args entry :=
    ⟨⟨rfl,rfl⟩,memory st fr2 returnable h.injective csp sins coss,
      MxcsrMasked.of_saved controls (maskedControl ctrl),small,
      constants (fun a k lo hi => fr2.readable (h.coefficients a k lo hi).1),returnsBelowLimit⟩
  obtain ⟨o,⟨abi,frame,_⟩,resume⟩ := StepsLe.call (Musl.Libm.Sincosf.within Musl.Libm.Frozen.lookups.trig) Pair.lookup call pre
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have enterNext : Thread.enter Img.image "forward" 35 o.values o.store [] = some (block 35 (b35 π) o.values o.store) := by
    rw [Thread.enter_of_func Pair.lookup]; rfl
  have finish := resume _ accept enterNext
  refine ⟨o.values,o.store,incoming.trans finish,?_,saved.trans abi.2.2,returned st fr2 csp sins coss frame⟩
  rw [abi.2.1,csp]
  unfold sp
  bv_omega

/-- From the start of a rotary pair through both trigonometric calls and their
hardware returns. The two output words and 104 bytes of stack scratch are the frame. -/
theorem run (m : KernelData) (v : Regs) {i p : Nat} (pair : i < 2048) (position : p < 512)
    (index : (word v 13).setWidth 32 = BitVec.ofNat 32 (2*i)) (head : (word v 3).setWidth 32 = 128)
    (ctrl : Powf.DefaultControl v) (h : Pair.MemoryPre m (word v 4) p) (st : Stack m (word v 4))
    (output : word v 15 = word v 4+296) :
    ∃ w n, StepsLe Img.image 263 (block 33 (b33 Img.place_forward) v m) (block 35 (b35 Img.place_forward) w n) ∧
      word w 4 = word v 4 ∧ savedControls w = savedControls v ∧ KeptBytes m n (writes (word v 4)) := by
  obtain ⟨w,n,steps,sp,kept,frame⟩ := runKept m v pair position index head ctrl h st output
  exact ⟨w,n,steps,sp,kept.2.2.2.2.2.2,frame⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Rotation
