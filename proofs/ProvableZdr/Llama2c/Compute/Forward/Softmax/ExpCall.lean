import ProvableZdr.Llama2c.Compute.Forward.Softmax
import ProvableZdr.Llama2c.Musl.Libm.Expf

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Exp
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def stackWrites (sp : BitVec 64) : List Range := [(sp+8,4),(sp-8,8),(sp-8-4,4)]

structure Space (cm : CodeMap) (π πe : Placement) (m : KernelData) (sp : BitVec 64) : Prop where
  constants : Musl.Libm.Expf.Reads πe m
  returnBelow : (π.pc code 512).toNat < Memory.userLimit
  maximum : Readable m (sp+24) 4
  save : Writable cm m (sp+8) 4
  reload : Readable m (sp+8) 4
  push : Writable cm m (sp-8) 8
  retRead : Readable m (sp-8) 8
  scratch : Writable cm m (sp-8-4) 4
  scratchRead : Readable m (sp-8-4) 4
  separate : Apart m (sp-8) 8 (sp-8-4) 4

private theorem constantsKept {π m n W} (r : Musl.Libm.Expf.Reads π m) (f : KeptBytes m n W) : Musl.Libm.Expf.Reads π n :=
  ⟨⟨f.readable r.x0,r.x0Align,f.readable r.o0,f.readable r.u0⟩,f.readable r.e8,f.readable r.e7,
    f.readable r.e0,f.readable r.e1,f.readable r.e3,f.readable r.e4,f.readable r.e5,f.readable r.e6,
    fun i h => f.readable (r.table i h)⟩

theorem Space.kept {cm π πe m n sp W} (s : Space cm π πe m sp) (f : KeptBytes m n W) : Space cm π πe n sp :=
  ⟨constantsKept s.constants f,s.returnBelow,f.readable s.maximum,f.writable s.save,f.readable s.reload,
    f.writable s.push,f.readable s.retRead,f.writable s.scratch,f.readable s.scratchRead,Apart.of_space' f.space s.separate⟩

/-- RBX advances by one float before the call. The other callee-saved
    registers carry the end pointer and the head's enclosing state. -/
structure Advanced (v w : Regs) : Prop where
  cursor : word w 3 = word v 3+4
  bp : word w 5 = word v 5
  r12 : word w 12 = word v 12
  stop : word w 13 = word v 13
  r14 : word w 14 = word v 14
  r15 : word w 15 = word v 15
  controls : savedControls w = savedControls v

theorem Advanced.after {v a w} (r : Advanced v a) (k : CalleeSavedKept a w) : Advanced v w :=
  ⟨k.1.trans r.cursor,k.2.1.trans r.bp,k.2.2.1.trans r.r12,k.2.2.2.1.trans r.stop,
    k.2.2.2.2.1.trans r.r14,k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.controls⟩

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

/-- Call expf on one centered attention score and check its return PC. -/
theorem call (look : Musl.Libm.Expf.Lookups img πe) {v : Regs} {m} (s : Space img.code π πe m (word v 4))
    (input : Readable m (word v 3) 4) (mx : MxcsrMasked v) :
    ∃ w n, StepsLe img 55 (atBlock 68 (b68 π) v m) (atBlock 69 (b69 π) w n) ∧
      word w 4 = word v 4 ∧ Advanced v w ∧ KeptBytes m n (stackWrites (word v 4)) := by
  let pc := π.pc code 512
  let spill := memStore m (word v 4+8) (movsStoreSpec 32 (Value.get 128 v[25]))
  let k := memStore spill (word v 4-8) pc
  have f : KeptBytes m spill [(word v 4+8,4)] := KeptBytes.store ..
  have pushed : KeptBytes spill k [(word v 4-8,8)] := KeptBytes.store ..
  have frame := f.trans pushed
  have site : ∃ a, (atBlock 68 (b68 π) v m).blockStep img = .ofOption
      (Thread.enterFn img "expf" a k [.call "forward" 69 (some ⟨64,pc⟩)]) ∧
      word a 4 = word v 4-8 ∧ Advanced v a := by
    have maximum := s.maximum
    have save := s.save
    have push := s.push
    change (Value.get 32 v[39]).extractLsb' 7 6 = 63 at mx
    simp only [word] at input maximum save push
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b68_eval]
    simp only [input,mx,maximum,save,writable_memStore_iff,push,↓reduceIte,Thread.transfer_call_fn]
    refine ⟨?_,?step,?_,?_⟩
    case step => rfl
    · rfl
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by scalar_controls v⟩
  obtain ⟨a,site,sp,reg⟩ := site
  let c : Call := ⟨a,k⟩
  have rsp : c.rsp = word v 4-8 := sp
  have ret : c.ret = pc := by
    unfold Call.ret; rw [rsp]; exact memLoad_memStore_kernel img.code spill _ (by decide) (by decide) pc (f.writable s.push)
  have scratch : Musl.Libm.Scratch.address c 4 = word v 4-8-4 := by unfold Musl.Libm.Scratch.address; rw [rsp]; rfl
  have ready : (Musl.Libm.Expf.spec img πe).pre c a k :=
    ⟨⟨rfl,rfl⟩,⟨⟨rsp ▸ frame.readable s.retRead,ret ▸ s.returnBelow⟩,MxcsrMasked.of_saved reg.controls mx,
      constantsKept s.constants frame,scratch ▸ frame.writable s.scratch,
      by rw [rsp,scratch]; exact Apart.of_space' frame.space s.separate⟩,scratch ▸ frame.readable s.scratchRead⟩
  obtain ⟨o,⟨abi,writes,_⟩,resume⟩ := StepsLe.call (Musl.Libm.Expf.within look) lookup site ready
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have entry : Thread.enter img "forward" 69 o.values o.store [] = some (atBlock 69 (b69 π) o.values o.store) := by
    rw [Thread.enter_of_func lookup]; rfl
  rw [scratch] at writes
  refine ⟨o.values,o.store,(resume _ accept entry).mono (by change max 1 ((counts 68).length-0)+43 ≤ 55; decide),
    ?_,reg.after abi.2.2,frame.trans writes⟩
  rw [abi.2.1,rsp]; exact BitVec.sub_add_cancel ..

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Exp
