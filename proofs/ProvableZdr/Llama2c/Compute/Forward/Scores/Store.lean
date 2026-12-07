import ProvableZdr.Llama2c.Compute.Forward.Scores.Row

namespace ProvableZdr.Llama2c.Compute.Forward.Scores
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.forward
set_option maxRecDepth 18000

structure Stable (v w : Regs) : Prop where
  saved : Keep v w
  r8 : w[8]=v[8]
  r9 : w[9]=v[9]
  cache : w[11]=v[11]
  divisor : w[25]=v[25]
  df : w[22]=v[22]

theorem Live.stable {a b} (r : Live a b) : Stable a b :=
  ⟨r.saved,r.r8,r.r9,r.cache,r.divisor,r.df⟩

theorem Stable.trans {a b c} (r : Stable a b) (s : Stable b c) : Stable a c :=
  ⟨r.saved.trans s.saved,s.r8.trans r.r8,s.r9.trans r.r9,s.cache.trans r.cache,s.divisor.trans r.divisor,s.df.trans r.df⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "forward"=some (ir π))
include lookup

/-- Divide the score by the square root of the head width, store it, advance
    both the score and cache cursors, and select the next time or the softmax. -/
theorem storeRow {v : Regs} {m} (slot : Readable m (word v 4+16) 8)
    (stride : memLoad m (word v 4+16) 64=4096) (mx : MxcsrMasked v) (wr : Writable img.code m (word v 10) 4) :
    ∃ w n, StepsLe img 16 (atBlock 59 (b59 π) v m)
      (if word v 10+4=word v 13 then atBlock 64 (b64 π) w n else atBlock 60 (b60 π) w n) ∧
      word w 10=word v 10+4 ∧ word w 7=word v 7+4096 ∧ Stable v w ∧ KeptBytes m n [(word v 10,4)] := by
  have move : ∃ w n, (atBlock 59 (b59 π) v m).blockStep img = .next
      (if word v 10+4=word v 13 then atBlock 64 (b64 π) w n else atBlock 60 (b60 π) w n) ∧
      word w 10=word v 10+4 ∧ word w 7=word v 7+4096 ∧ Stable v w ∧ KeptBytes m n [(word v 10,4)] := by
    change (Value.get 32 v[39]).extractLsb' 7 6=63 at mx
    by_cases done_ : word v 10+4=word v 13
    all_goals
      first | have flag := eq_false done_ | have flag := eq_true done_
      simp only [atBlock,word] at flag slot stride wr ⊢
      rw [Thread.blockStep_enter lookup,b59_eval]
      extract_lets
      simp only [mx,slot,stride,wr,cmpSpec_ZF,beq_iff_eq,flag,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
      refine ⟨?_,?_,?go,?_,?_,?_,?_⟩
      case go => rfl
      · rfl
      · rfl
      · exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl⟩
      · exact KeptBytes.store ..
  obtain ⟨w,n,go,rest⟩ := move
  exact ⟨w,n,StepsLe.blockAt lookup go (by decide : max 1 (counts 59).length ≤ 16),rest⟩

theorem nextRow {v : Regs} {m} (width : word v 3=128) (rd : Readable m (word v 4+40) 4)
    (limit : memLoad m (word v 4+40) 32=127) :
    ∃ w, StepsLe img 16 (atBlock 60 (b60 π) v m) (atBlock 51 (b51 π) w m) ∧ Live v w := by
  have first : ∃ a, (atBlock 60 (b60 π) v m).blockStep img = .next (atBlock 61 (b61 π) a m) ∧ Live v a := by
    simp only [word] at width
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b60_eval]
    let t := testFlags ((128 : BitVec 64).setWidth 32 &&& (128 : BitVec 64).setWidth 32)
    have flag : (t.ZF.getD false || t.SF.getD false != t.OF.getD false)=false := by decide
    dsimp only [t] at flag
    simp only [width,flag,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?go,?_⟩
    case go => rfl
    exact ⟨by scalar_keep_regs v,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,go,va⟩ := first
  have next : ∃ w, (atBlock 61 (b61 π) a m).blockStep img = .next (atBlock 51 (b51 π) w m) ∧ Live a w := by
    have sp := va.saved.2.1
    simp only [word] at rd limit
    have rdA : Readable m (Value.get 64 a[4]+40) 4 := by rw [sp]; exact rd
    have boundA : memLoad m (Value.get 64 a[4]+40) 32=127 := by rw [sp]; exact limit
    unfold atBlock
    rw [Thread.blockStep_enter lookup,b61_eval]
    simp only [rdA,boundA,show (!((cmpSpec (127 : BitVec 32) 2).CF || (cmpSpec (127 : BitVec 32) 2).ZF))=true by decide,
      ↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨by scalar_keep_regs a,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,step,aw⟩ := next
  have one := StepsLe.blockAt lookup go (by decide : max 1 (counts 60).length ≤ 8)
  have two := StepsLe.blockAt lookup step (by decide : max 1 (counts 61).length ≤ 8)
  exact ⟨w,one.trans two,va.trans aw⟩

end ProvableZdr.Llama2c.Compute.Forward.Scores
