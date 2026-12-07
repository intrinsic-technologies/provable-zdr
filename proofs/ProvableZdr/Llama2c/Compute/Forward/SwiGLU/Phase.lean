import ProvableZdr.Llama2c.Compute.Forward.SwiGLU.Loop
import ProvableZdr.Llama2c.Img.Evals77

namespace ProvableZdr.Llama2c.Compute.Forward.SwiGLU
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

noncomputable def oneAddress (π : Placement) := π.pc code 881+8+(π.rel32 code 23).signExtend 64
def savedInput (v : Regs) (m : KernelData) := memStore m (word v 4+32) (word v 5)
noncomputable def initialMem (π : Placement) (v : Regs) (m : KernelData) :=
  memStore (savedInput v m) (word v 4+24) (movsStoreSpec 32 (movsLoadSpec 32 (memLoad m (oneAddress π) 32)))

def loopWrites (v : Regs) : List Range :=
  [(word v 4+8,4),(word v 4-8,8),(word v 4-8-4,4),(word v 5,44032)]

structure Prepared (v a : Regs) : Prop where
  sp : word a 4 = word v 4
  first : word a 15 = word v 5
  gate : word a 5 = word v 15
  stop : word a 3 = cell (word v 5) 11008
  r12 : word a 12 = word v 12
  r13 : word a 13 = ((word v 9).setWidth 32).setWidth 64
  r14 : word a 14 = word v 14
  controls : savedControls a = savedControls v

structure PhasePost (v w : Regs) : Prop where
  sp : word w 4 = word v 4
  first : word w 5 = word v 5
  cursor : word w 15 = cell (word v 5) 11008
  size : (word w 9).setWidth 32 = (word v 9).setWidth 32
  r12 : word w 12 = word v 12
  r13 : word w 13 = ((word v 9).setWidth 32).setWidth 64
  r14 : word w 14 = word v 14
  controls : savedControls w = savedControls v

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem setup {v : Regs} {m} (len : Readable m (word v 4+248) 8)
    (bytes : memLoad m (word v 4+248) 64 = 44032) (one : Readable m (oneAddress π) 4)
    (save : Writable img.code m (word v 4+32) 8) (constant : Writable img.code m (word v 4+24) 4) :
    ∃ a, StepsLe img 18 (atBlock 134 (b134 π) v m) (atBlock 135 (b135 π) a (initialMem π v m)) ∧ Prepared v a := by
  have go : ∃ a, (atBlock 134 (b134 π) v m).blockStep img = .next (atBlock 135 (b135 π) a (initialMem π v m)) ∧
      Prepared v a := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b134_eval]
    simp only [oneAddress,word] at len one save constant bytes
    simp only [len,one,save,constant,writable_memStore_iff,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    change word v 5 + memLoad m (Value.get 64 v[4]+248) 64 = _
    rw [bytes]; rfl
  obtain ⟨a,step,h⟩ := go
  exact ⟨a,StepsLe.blockAt lookup step (by decide : max 1 (counts 134).length ≤ 18),h⟩

private theorem restore {v a b : Regs} {m} (ra : Prepared v a) (rb : Cursor a b 11008)
    (read : Readable m (word b 4+32) 8) (base : memLoad m (word b 4+32) 64 = word v 5) :
    ∃ w, StepsLe img 4 (atBlock 137 (b137 π) b m) (atBlock 138 (b138 π) w m) ∧ PhasePost v w := by
  have go : ∃ w, (atBlock 137 (b137 π) b m).blockStep img = .next (atBlock 138 (b138 π) w m) ∧ PhasePost v w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b137_eval]
    simp only [word] at read
    simp only [read,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨rb.sp.trans ra.sp,base,rb.first.trans (congrArg (cell · 11008) ra.first),?_,
      rb.r12.trans ra.r12,rb.r13.trans ra.r13,rb.r14.trans ra.r14,rb.controls.trans ra.controls⟩
    change (((word b 13).setWidth 32).setWidth 64).setWidth 32 = _
    rw [rb.r13,ra.r13]; simp
  obtain ⟨w,step,h⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide : max 1 (counts 137).length ≤ 4),h⟩

/-- From the positive-width SiLU setup through restoration of the first hidden
    vector pointer, ready for quantization at block 138. -/
theorem phase (look : Musl.Libm.Expf.Lookups img πe) {v : Regs} {m} (s : CallSpace img.code π πe m (word v 4))
    (mx : MxcsrMasked v) (stack : Readable m (word v 4) 256)
    (bytes : memLoad m (word v 4+248) 64 = 44032) (one : Readable m (oneAddress π) 4)
    (save : Writable img.code m (word v 4+32) 8) (constant : Writable img.code m (word v 4+24) 4)
    (first : Readable m (word v 5) 44032) (gate : Readable m (word v 15) 44032)
    (wr : Writable img.code m (word v 5) 44032)
    (apart : ∀ w ∈ (word v 4+24,4)::loopWrites v, Apart m (word v 4+32) 8 w.1 w.2) :
    ∃ w n, StepsLe img 748566 (atBlock 134 (b134 π) v m) (atBlock 138 (b138 π) w n) ∧
      PhasePost v w ∧ KeptBytes m n ([(word v 4+32,8),(word v 4+24,4)] ++ loopWrites v) := by
  have atOffset {off len : Nat} (ha : Fits off len 256) := ha.read stack
  obtain ⟨a,init,ra⟩ := setup lookup (atOffset (⟨by decide,by decide⟩ : Fits 248 8 256)) bytes one save constant
  have f : KeptBytes m (savedInput v m) [(word v 4+32,8)] := KeptBytes.store ..
  have g : KeptBytes (savedInput v m) (initialMem π v m) [(word v 4+24,4)] := KeptBytes.store ..
  have prepared := f.trans g
  have equal : writes a = loopWrites v := by simp only [writes,loopWrites,ra.sp,ra.first]
  obtain ⟨b,n,kernel,rb,frame⟩ := run lookup look (ra.sp.symm ▸ s.kept prepared)
    (MxcsrMasked.of_saved ra.controls mx)
    (by rw [ra.sp]; exact prepared.readable (atOffset (⟨by decide,by decide⟩ : Fits 24 4 256)))
    (by rw [ra.sp]; exact prepared.readable (atOffset (⟨by decide,by decide⟩ : Fits 8 4 256)))
    (ra.first.symm ▸ prepared.readable first) (ra.gate.symm ▸ prepared.readable gate)
    (ra.first.symm ▸ prepared.writable wr) (ra.first.symm ▸ ra.stop)
  rw [equal] at frame
  have field : Readable m (word v 4+32) 8 := atOffset (⟨by decide,by decide⟩ : Fits 32 8 256)
  have remain := g.trans frame
  have pointer : memLoad n (word v 4+32) 64 = word v 5 := by
    refine (remain.load field.1 ?_).trans (memLoad_memStore_kernel img.code m (word v 4+32) (by decide) (by decide) (word v 5) save)
    intro w hw
    exact Apart.of_space' f.space (apart w hw)
  have sp := rb.sp.trans ra.sp
  have full := prepared.trans frame
  obtain ⟨w,exit,regs⟩ := restore lookup ra rb (sp.symm ▸ full.readable field) (sp.symm ▸ pointer)
  exact ⟨w,n,((init.trans kernel).trans exit).mono (by decide),regs,full⟩

end ProvableZdr.Llama2c.Compute.Forward.SwiGLU
