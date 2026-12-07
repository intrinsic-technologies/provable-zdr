import ProvableZdr.Llama2c.Compute.Forward.Softmax.Maximum

namespace ProvableZdr.Llama2c.Compute.Forward.Softmax.Scan
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Scores (atBlock)
open Exp (scoreAt)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def expWrites (sp buf : BitVec 64) (pos : Nat) := Exp.stackWrites sp ++ [(buf,4*(pos+1))]
def writes (sp buf : BitVec 64) (pos : Nat) := [(sp+80,4),(sp+24,4)] ++ expWrites sp buf pos

structure Prepared (v a : Regs) (buf : BitVec 64) : Prop where
  first : word a 3 = buf
  sp : word a 4 = word v 4
  bp : word a 5 = word v 5
  r12 : word a 12 = word v 12
  r13 : word a 13 = word v 13
  r14 : word a 14 = word v 14
  r15 : word a 15 = word v 9
  controls : savedControls a = savedControls v

variable {img : Image KernelData} {π πe : Placement} (lookup : img.func "forward" = some (ir π))
include lookup

private theorem setup {v a : Regs} {m} (l : Maximum.Live v a) (rd : Readable m (word v 4+64) 8)
    (save : Writable img.code m (word v 4+80) 4) (maximum : Writable img.code m (word v 4+24) 4) :
    ∃ b k, StepsLe img 12 (atBlock 67 (b67 π) a m) (atBlock 68 (b68 π) b k) ∧ Prepared v b (Maximum.base v m) ∧
      KeptBytes m k [(word v 4+80,4),(word v 4+24,4)] ∧
      KeptBytes (memStore m (word v 4+80) ((word v 3).setWidth 32)) k [(word v 4+24,4)] := by
  obtain ⟨ks,r9⟩ := l
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := ks
  simp only [word] at rd save maximum
  have addr : Value.get 64 a[4] = Value.get 64 v[4] := congrArg (Value.get 64) sp
  have bval : Value.get 64 a[3] = Value.get 64 v[3] := congrArg (Value.get 64) bx
  have move : ∃ b k, (atBlock 67 (b67 π) a m).blockStep img = .next (atBlock 68 (b68 π) b k) ∧
      Prepared v b (Maximum.base v m) ∧ KeptBytes m k [(word v 4+80,4),(word v 4+24,4)] ∧
      KeptBytes (memStore m (word v 4+80) ((word v 3).setWidth 32)) k [(word v 4+24,4)] := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b67_eval]
    simp only [addr,bval,rd,save,writable_memStore_iff,maximum,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?_,?go,?_,?_,?_⟩
    case go => rfl
    · refine ⟨rfl,addr,congrArg (Value.get 64) bp,congrArg (Value.get 64) r12,congrArg (Value.get 64) r13,
        congrArg (Value.get 64) r14,?_,ctrl⟩
      change (Value.get 64 a[9]).setWidth 64 = Value.get 64 v[9]
      rw [r9]
      rfl
    · exact (KeptBytes.store ..).trans (KeptBytes.store ..)
    · exact KeptBytes.store ..
  obtain ⟨b,k,step,rest⟩ := move
  exact ⟨b,k,StepsLe.blockAt lookup step (by decide : max 1 (counts 67).length ≤ 12),rest⟩

/-- Run the complete maximum and expf scans from the first score load. The
    value saved for the following normalization survives every expf call and
    score write. R15 retains the enclosing head's R9. -/
theorem run (look : Musl.Libm.Expf.Lookups img πe) {v m pos} (p : Maximum.Input v m pos)
    (mx : MxcsrMasked v) (s : Exp.Space img.code π πe m (word v 4)) (out : Writable img.code m (Maximum.base v m) (4*(pos+1)))
    (stop : word v 13 = scoreAt (Maximum.base v m) (pos+1))
    (save : Writable img.code m (word v 4+80) 4) (maximum : Writable img.code m (word v 4+24) 4)
    (apart : ∀ r ∈ (word v 4+24,4)::expWrites (word v 4) (Maximum.base v m) pos, Apart m (word v 4+80) 4 r.1 r.2) :
    ∃ w n, StepsLe img (31+10*pos+72*(pos+1)) (atBlock 64 (b64 π) v m) (atBlock 70 (b70 π) w n) ∧
      word w 4 = word v 4 ∧ word w 3 = word v 13 ∧ word w 13 = word v 13 ∧
      word w 15 = word v 9 ∧ word w 5 = word v 5 ∧ word w 12 = word v 12 ∧ word w 14 = word v 14 ∧
      savedControls w = savedControls v ∧ memLoad n (word v 4+80) 32 = (word v 3).setWidth 32 ∧
      KeptBytes m n (writes (word v 4) (Maximum.base v m) pos) := by
  obtain ⟨a,scan,l⟩ := Maximum.run lookup p mx
  obtain ⟨b,k,init,regs,frame,last⟩ := setup lookup l ((⟨by decide,by decide⟩ : Fits 64 8 160).read p.stack) save maximum
  have end_ : word b 13 = scoreAt (word b 3) (pos+1) := by rw [regs.r13,regs.first,stop]
  obtain ⟨w,n,exps,r,updated⟩ := Exp.exponentials lookup look p.position end_ (MxcsrMasked.of_saved regs.controls mx)
    (regs.sp.symm ▸ s.kept frame) (regs.first.symm ▸ frame.readable p.scores) (regs.first.symm ▸ frame.writable out)
  have foot : Exp.writes b (pos+1) = expWrites (word v 4) (Maximum.base v m) pos := by
    simp only [Exp.writes,expWrites,regs.sp,regs.first]
  rw [foot] at updated
  have spill : KeptBytes m (memStore m (word v 4+80) ((word v 3).setWidth 32)) [(word v 4+80,4)] := KeptBytes.store ..
  have read : Readable m (word v 4+80) 4 := (⟨by decide,by decide⟩ : Fits 80 4 160).read p.stack
  have saved : memLoad n (word v 4+80) 32 = (word v 3).setWidth 32 := by
    apply Eq.trans _ (memLoad_memStore_kernel img.code m _ (by decide) (by decide) _ save)
    apply (last.trans updated).load read.1
    intro range hr
    exact Apart.of_space' spill.space (apart range hr)
  exact ⟨w,n,((scan.trans init).trans exps).mono (by omega),r.sp.trans regs.sp,r.cursor.trans (end_.symm.trans regs.r13),
    r.stop.trans regs.r13,r.r15.trans regs.r15,r.bp.trans regs.bp,r.r12.trans regs.r12,r.r14.trans regs.r14,
    r.controls.trans regs.controls,saved,frame.trans updated⟩

end ProvableZdr.Llama2c.Compute.Forward.Softmax.Scan
