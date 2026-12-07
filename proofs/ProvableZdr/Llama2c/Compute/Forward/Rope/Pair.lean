import ProvableZdr.Llama2c.Compute.Forward.Rope.Angle.Reduced
import ProvableZdr.Llama2c.Compute.Forward.Rope.PowerFrame

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Pair
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000

theorem lookup : Img.image.func "forward" = some (ir Img.place_forward) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨fn,Img.place_forward⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "forward")) rfl

/-- The two coefficient pages and the slots read by blocks 33 and 34 share the
caller's address space. Only the eight-byte hardware return slot is overwritten. -/
structure MemoryPre (m : KernelData) (sp : BitVec 64) (p : Nat) : Prop where
  injective : AllInjective m
  coefficients : Powf.Coefficients m
  stack : Readable m sp 36
  retRead : Readable m (sp-8) 8
  retWrite : Writable Img.image.code m (sp-8) 8
  lower : 8 ≤ sp.toNat
  separate : NumDisjoint (0x413000,8192) (sp-8,8)
  head : memLoad m (sp+8) 32 = 0x43000000
  position : memLoad m (sp+24) 32 = positionBits p
  one : memLoad m (sp+32) 32 = 0x3f800000

private theorem coeffPush {m sp p} (h : MemoryPre m sp p) (pc : BitVec 64) :
    Powf.Coefficients (memStore m (sp-8) pc) := by
  intro a k lo hi
  obtain ⟨read,load⟩ := h.coefficients a k lo hi
  have kept := KeptBytes.store m (sp-8) pc
  refine ⟨kept.readable read,Eq.trans ?_ load⟩
  apply kept.load_disj h.injective
  · simpa using read.1
  · intro w member
    rcases List.mem_singleton.mp member with rfl
    refine ⟨h.retWrite.1,?_⟩
    have sep := h.separate
    change 0x413000 + 8192 ≤ (sp-8).toNat ∨ (sp-8).toNat + 8 ≤ 0x413000 at sep
    change a.toNat + 8*k/8 ≤ (sp-8).toNat ∨ (sp-8).toNat + 8 ≤ a.toNat
    omega

private theorem slot {m sp p} (h : MemoryPre m sp p) (d : Nat) (endSlot : d+4 ≤ 36) (pc : BitVec 64) :
    Readable m (sp+BitVec.ofNat 64 d) 4 ∧
      memLoad (memStore m (sp-8) pc) (sp+BitVec.ofNat 64 d) 32 = memLoad m (sp+BitVec.ofNat 64 d) 32 := by
  have addr := toNat_add_ofNat h.stack.1 (by omega : d < 36)
  have read : Readable m (sp+BitVec.ofNat 64 d) 4 := by apply h.stack.sub <;> rw [addr] <;> omega
  refine ⟨read,memLoad_memStore_apart_kernel m pc read.1 (h.injective.apart read.1 h.retWrite.1 (Or.inr ?_))⟩
  change (sp-8).toNat+8 ≤ (sp+BitVec.ofNat 64 d).toNat
  have sub : (sp-8).toNat = sp.toNat-8 := rsp_sub_toNat h.lower
  rw [addr,sub]; have := h.lower; omega

private theorem trigLookup : Img.image.func "sincosf" = some (Img.Fn.sincosf.ir Img.place_sincosf) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.sincosf.fn,Img.place_sincosf⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "sincosf")) rfl

private theorem saved {v a : Regs} (ctrl : savedControls a = savedControls v)
    (regs : ∀ g, g ∈ [3,5,12,13,14,15] → ∀ h : g < Reg.count, word a g h = word v g h) : CalleeSavedKept v a :=
  ⟨regs 3 (by decide) (by decide), regs 5 (by decide) (by decide), regs 12 (by decide) (by decide),
    regs 13 (by decide) (by decide), regs 14 (by decide) (by decide), regs 15 (by decide) (by decide),ctrl⟩

/-- Execute the real powf call and its guarded hardware return, then evaluate the
actual argument of the following sincosf call for an arbitrary release pair and position. -/
theorem shortCallKept (m : KernelData) (v : Regs) {i p : Nat} (pair : i < 2048) (position : p < 512)
    (index : (word v 13).setWidth 32 = BitVec.ofNat 32 (2*i)) (head : (word v 3).setWidth 32 = 128)
    (ctrl : Powf.DefaultControl v) (h : MemoryPre m (word v 4) p) :
    let π := Img.place_forward
    let pushed := memStore m (word v 4-8) (π.pc code 279)
    ∃ w args, StepsLe Img.image ((counts 33).length+118) (block 33 (b33 π) v m) (block 34 (b34 π) w pushed) ∧
      (block 34 (b34 π) w pushed).blockStep Img.image =
        .ofOption (Thread.enterFn Img.image "sincosf" args (memStore pushed (word v 4-8) (π.pc code 286))
        [.call "forward" 35 (some ⟨64,π.pc code 286⟩)]) ∧
      Musl.Libm.RemPio2f.small args ∧ word args 7 = word v 4+300 ∧ word args 6 = word v 15 ∧
      word args 4 = word v 4-8 ∧ CalleeSavedKept v args := by
  let sp := word v 4
  let π := Img.place_forward
  let pc := π.pc code 279
  let pushed := memStore m (sp-8) pc
  have base := h.coefficients (baseAddress π) 4 (by rw [frozenBase.1]; decide) (by rw [frozenBase.1]; decide)
  have bits : Powf.rom (baseAddress π) 32 = 0x461c4000 := by rw [frozenBase.1]; exact congrArg (BitVec.ofNat 32) frozenBase.2
  have headSlot := slot h 8 (by decide) pc
  obtain ⟨a,call,x,y,bound,argSp,argCtrl⟩ := powerCall lookup pair v index head (maskedControl ctrl) base.1 (base.2.trans bits) headSlot.1 h.head h.retWrite
  have first := saved argCtrl (fun g hg hs => powerSavedGpr lookup Powf.lookup pair index head (maskedControl ctrl) base.1 headSlot.1 h.retWrite g hg hs call)
  let child : Call := ⟨a,pushed⟩
  have childSp : child.rsp = sp-8 := argSp
  have ret : child.ret = pc := by
    unfold Call.ret
    rw [childSp]
    exact memLoad_memStore_kernel Img.image.code m (sp-8) (by decide) (by decide) pc h.retWrite
  have frame : KeptBytes m pushed [(sp-8,8)] := KeptBytes.store m _ pc
  have pre : Powf.spec.pre (child,headPair i) a pushed := by
    refine ⟨⟨rfl,rfl⟩,⟨childSp ▸ frame.readable h.retRead,?_⟩,bound,Powf.inputsAt ctrl bound x y,
      (congrArg Prod.snd argCtrl).trans ctrl,coeffPush h pc⟩
    rw [ret]; decide +kernel
  obtain ⟨o,⟨abi,mem,pow⟩,resume⟩ := StepsLe.call Powf.contract lookup call pre
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have enterNext : Thread.enter Img.image "forward" 34 o.values o.store [] = some (block 34 (b34 π) o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have steps := resume _ accept enterNext
  have spOut : word o.values 4 = sp := by rw [abi.2.1,childSp]; bv_omega
  have controls : savedControls o.values = savedControls v := abi.2.2.2.2.2.2.2.2.trans argCtrl
  change o.store = pushed at mem
  rw [mem] at steps
  have one := slot h 32 (by decide) pc
  have pos := slot h 24 (by decide) pc
  obtain ⟨args,sc,short,a7,a6,a4,ac⟩ := Angle.shortCall lookup o.values bound position ((congrArg Prod.snd controls).trans ctrl) pow
    (by rw [spOut]; exact frame.readable one.1) (by rw [spOut]; exact one.2.trans h.one)
    (by rw [spOut]; exact frame.readable pos.1)
    (by rw [spOut]; exact pos.2.trans h.position) (by rw [spOut]; exact frame.writable h.retWrite)
  have rawSp : Value.get 64 o.values[4] = sp := spOut
  have second := saved ac (fun g hg hs => sincosSavedGpr lookup trigLookup (maskedControl ((congrArg Prod.snd controls).trans ctrl))
    (by rw [rawSp]; exact frame.readable one.1) (by rw [rawSp]; exact frame.readable pos.1)
    (by rw [rawSp]; exact frame.writable h.retWrite) g hg hs sc)
  have throughPow := first.trans abi.2.2
  rw [spOut] at sc a7 a4
  exact ⟨o.values,args,steps,sc,short,a7,a6.trans throughPow.2.2.2.2.2.1,a4,throughPow.trans second⟩

/-- Execute the real powf call and its guarded hardware return, then evaluate the
actual argument of the following sincosf call for an arbitrary release pair and position. -/
theorem shortCall (m : KernelData) (v : Regs) {i p : Nat} (pair : i < 2048) (position : p < 512)
    (index : (word v 13).setWidth 32 = BitVec.ofNat 32 (2*i)) (head : (word v 3).setWidth 32 = 128)
    (ctrl : Powf.DefaultControl v) (h : MemoryPre m (word v 4) p) :
    let π := Img.place_forward
    let pushed := memStore m (word v 4-8) (π.pc code 279)
    ∃ w args, StepsLe Img.image ((counts 33).length+118) (block 33 (b33 π) v m) (block 34 (b34 π) w pushed) ∧
      (block 34 (b34 π) w pushed).blockStep Img.image =
        .ofOption (Thread.enterFn Img.image "sincosf" args (memStore pushed (word v 4-8) (π.pc code 286))
        [.call "forward" 35 (some ⟨64,π.pc code 286⟩)]) ∧
      Musl.Libm.RemPio2f.small args ∧ word args 7 = word v 4+300 ∧ word args 6 = word v 15 ∧
      word args 4 = word v 4-8 ∧ savedControls args = savedControls v := by
  obtain ⟨w,a,steps,call,bound,sin,cos,sp,kept⟩ := shortCallKept m v pair position index head ctrl h
  exact ⟨w,a,steps,call,bound,sin,cos,sp,kept.2.2.2.2.2.2⟩

end ProvableZdr.Llama2c.Compute.Forward.Rope.Pair
