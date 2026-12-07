import ProvableZdr.Llama2c.Compute.Forward.Scores.Select

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
open Prelude.Execution.CallingConvention (mxcsrControlBits)
set_option maxRecDepth 18000

private theorem Selection.after {v a w m head} (s : Selection v a m head) (r : Stable a w)
    (score : w[10]=a[10]) : Selection v w m head := by
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := r.saved
  exact ⟨bx.trans s.width,sp.trans s.stack,(congrArg (Value.get 64) bp).trans s.row,r.r8.trans s.r8,
    r.r9.trans s.bytes,(congrArg (Value.get 64) score).trans s.score,(congrArg (Value.get 64) r.cache).trans s.keys,
    (congrArg (Value.get 64) r12).trans s.index,(congrArg (Value.get 64) r13).trans s.stop,r14.trans s.headCursor,
    r15.trans s.query,r.df.trans s.df,by unfold divisorBits; rw [r.divisor]; exact s.divisor,ctrl.trans s.controls⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
include lookup

/-- Enter the packed score path with the selected first key and the end
    pointer for the score prefix. The release bound at stack offset 40 is 127. -/
theorem beginRows {v : Regs} {m head} (range : head<32) (number : word v 2=BitVec.ofNat 64 head)
    (width : word v 3=128) (stack : Readable m (word v 4) 152) (keys : Readable m (word v 7+248) 8)
    (one : memLoad m (word v 4+140) 32=1) (ctrl : mxcsrControlBits (Value.get 32 v[39])=mxcsrControlBits 0x1f80)
    (bound : memLoad m (word v 4+40) 32=127) :
    ∃ w, StepsLe img 40 (atBlock 47 (b47 π) v m) (atBlock 51 (b51 π) w m) ∧ Selection v w m head ∧ word w 7=rowIndex v m head := by
  obtain ⟨a,select,s⟩ := selectKey lookup range number width stack keys one ctrl
  have copy : ∃ b, (atBlock 48 (b48 π) a m).blockStep img=.next (atBlock 49 (b49 π) b m) ∧
      Stable a b ∧ b[10]=a[10] ∧ word b 7=word a 12 := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b48_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨by scalar_keep_regs a,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨b,copied,ab,score,ix⟩ := copy
  have sb := s.after ab score
  have rd : Readable m (Value.get 64 b[4]+40) 4 := by
    rw [sb.stack]; exact (⟨by decide,by decide⟩ : Fits 40 4 152).read stack
  have limit : memLoad m (Value.get 64 b[4]+40) 32=127 := by rw [sb.stack]; exact bound
  have test : ∃ c, (atBlock 49 (b49 π) b m).blockStep img=.next (atBlock 50 (b50 π) c m) ∧ Live b c := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b49_eval]
    simp only [rd,limit,show ((cmpSpec (127 : BitVec 32) 2).CF || (cmpSpec (127 : BitVec 32) 2).ZF)=false by decide,
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨by scalar_keep_regs b,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨c,tested,bc⟩ := test
  have align : ∃ w, (atBlock 50 (b50 π) c m).blockStep img=.next (atBlock 51 (b51 π) w m) ∧ Live c w := by
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b50_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨by scalar_keep_regs c,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,aligned,cw⟩ := align
  have bw := bc.trans cw
  have first := StepsLe.blockAt lookup copied (by decide : max 1 (counts 48).length≤5)
  have check := StepsLe.blockAt lookup tested (by decide : max 1 (counts 49).length≤8)
  have packed := StepsLe.blockAt lookup aligned (by decide : max 1 (counts 50).length≤3)
  exact ⟨w,((select.trans first).trans check).trans packed,sb.after bw.stable bw.score,
    (congrArg (Value.get 64) bw.cacheIndex).trans (ix.trans s.index)⟩

end ProvableZdr.Llama2c.Compute.Forward.Scores
