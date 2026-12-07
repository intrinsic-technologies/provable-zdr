import ProvableZdr.Llama2c.Compute.Forward.Scores
import ProvableZdr.Llama2c.Musl.Libm.Expf
import ProvableZdr.Llama2c.Img.Evals78

namespace ProvableZdr.Llama2c.Compute.Forward.SwiGLU
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)

set_option maxRecDepth 16000
set_option maxHeartbeats 800000

noncomputable def signAddress (π : Placement) := π.pc code 893 + 7 + (π.rel32 code 24).signExtend 64

/-- Live caller data across the SiLU call. Both hidden-vector pointers have
    advanced before expf begins. RBX is the end of the first vector. -/
structure Advanced (v w : Regs) : Prop where
  stop : word w 3 = word v 3
  gate : word w 5 = word v 5 + 4
  r12 : word w 12 = word v 12
  r13 : word w 13 = word v 13
  r14 : word w 14 = word v 14
  input : word w 15 = word v 15 + 4
  controls : savedControls w = savedControls v

theorem Advanced.afterReturn {v a w} (p : Advanced v a) (r : CalleeSavedKept a w) : Advanced v w :=
  ⟨r.1.trans p.stop,r.2.1.trans p.gate,r.2.2.1.trans p.r12,r.2.2.2.1.trans p.r13,
    r.2.2.2.2.1.trans p.r14,r.2.2.2.2.2.1.trans p.input,r.2.2.2.2.2.2.trans p.controls⟩

structure CallSpace (cm : CodeMap) (π πe : Placement) (m : KernelData) (sp : BitVec 64) : Prop where
  signRead : Readable m (signAddress π) 16
  signAligned : HMod.hMod (signAddress π).toNat (16 : Nat) = 0
  constants : Musl.Libm.Expf.Reads πe m
  returnBelow : (π.pc code 896).toNat < Memory.userLimit
  spill : Writable cm m (sp+8) 4
  retWrite : Writable cm m (sp-8) 8
  retRead : Readable m (sp-8) 8
  scratch : Writable cm m (sp-8-4) 4
  scratchRead : Readable m (sp-8-4) 4
  separate : Apart m (sp-8) 8 (sp-8-4) 4

private theorem constantsKept {π m n W} (r : Musl.Libm.Expf.Reads π m) (f : KeptBytes m n W) :
    Musl.Libm.Expf.Reads π n :=
  ⟨⟨f.readable r.x0,r.x0Align,f.readable r.o0,f.readable r.u0⟩,f.readable r.e8,f.readable r.e7,
    f.readable r.e0,f.readable r.e1,f.readable r.e3,f.readable r.e4,f.readable r.e5,f.readable r.e6,
    fun i h => f.readable (r.table i h)⟩

theorem CallSpace.kept {cm π πe m n sp W} (s : CallSpace cm π πe m sp) (f : KeptBytes m n W) :
    CallSpace cm π πe n sp :=
  ⟨f.readable s.signRead,s.signAligned,constantsKept s.constants f,s.returnBelow,
    f.writable s.spill,f.writable s.retWrite,f.readable s.retRead,f.writable s.scratch,
    f.readable s.scratchRead,Apart.of_space' f.space s.separate⟩

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem enter {v : Regs} {m} (s : CallSpace img.code π πe m (word v 4))
    (input : Readable m (word v 15) 4) :
    ∃ a spill, (atBlock 135 (b135 π) v m).blockStep img = .ofOption
        (Thread.enterFn img "expf" a (memStore spill (word v 4-8) (π.pc code 896))
          [.call "forward" 136 (some ⟨64,π.pc code 896⟩)]) ∧
      word a 4 = word v 4-8 ∧ Advanced v a ∧ KeptBytes m spill [(word v 4+8,4)] := by
  obtain ⟨sr,sa,_,_,wr,push,_,_,_,_⟩ := s
  simp only [word,signAddress] at sr sa wr push input
  unfold atBlock
  rw [Thread.blockStep_enter lookup,b135_eval]
  simp only [sr,sa,wr,push,input,writable_memStore_iff,↓reduceIte]
  refine ⟨?_,?_,?go,?_,?_,?_⟩
  case go => rfl
  · rfl
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact KeptBytes.store ..

/-- The complete out-of-line expf call in block 135, including its return to
    forward. The only stack writes are the float spill, return word and expf scratch. -/
theorem call (look : Musl.Libm.Expf.Lookups img πe) {v : Regs} {m}
    (s : CallSpace img.code π πe m (word v 4)) (input : Readable m (word v 15) 4) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 54 (atBlock 135 (b135 π) v m) (atBlock 136 (b136 π) w n) ∧
      word w 4 = word v 4 ∧ Advanced v w ∧
      KeptBytes m n [(word v 4+8,4),(word v 4-8,8),(word v 4-8-4,4)] := by
  let sp := word v 4
  let pc := π.pc code 896
  obtain ⟨a,spill,go,rsp,adv,f⟩ := enter lookup s input
  let pushed := memStore spill (sp-8) pc
  let c : Call := ⟨a,pushed⟩
  have stack : c.rsp = sp-8 := rsp
  have pushedFrame : KeptBytes spill pushed [(sp-8,8)] := KeptBytes.store ..
  have frame := f.trans pushedFrame
  have ret : c.ret = pc := by
    unfold Call.ret; rw [stack]
    exact memLoad_memStore_kernel img.code spill (sp-8) (by decide) (by decide) pc (f.writable s.retWrite)
  have scratch : Musl.Libm.Scratch.address c 4 = sp-8-4 := by unfold Musl.Libm.Scratch.address; rw [stack]; rfl
  have returnable : c.Returnable := ⟨stack ▸ frame.readable s.retRead,ret ▸ s.returnBelow⟩
  have pre : (Musl.Libm.Expf.spec img πe).pre c a pushed :=
    ⟨⟨rfl,rfl⟩,⟨returnable,MxcsrMasked.of_saved adv.controls mx,constantsKept s.constants frame,
      scratch ▸ frame.writable s.scratch,by rw [stack,scratch]; exact Apart.of_space' frame.space s.separate⟩,
      scratch ▸ frame.readable s.scratchRead⟩
  obtain ⟨o,⟨abi,store,_⟩,resume⟩ := StepsLe.call (Musl.Libm.Expf.within look) lookup go pre
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have next : Thread.enter img "forward" 136 o.values o.store [] = some (atBlock 136 (b136 π) o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  have steps := resume _ accept next
  rw [scratch] at store
  refine ⟨o.values,o.store,steps.mono (by change max 1 ((counts 135).length-0) + 43 ≤ 54; decide),?_,adv.afterReturn abi.2.2,frame.trans store⟩
  rw [abi.2.1,stack]; exact BitVec.sub_add_cancel ..

end ProvableZdr.Llama2c.Compute.Forward.SwiGLU
