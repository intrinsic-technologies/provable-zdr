import ProvableZdr.Llama2c.Musl.Stdio.FtellEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem nonnegative {c v m} (r : Live c v) (pos : (word v 0).msb=false) :
    ∃ w, (block 3 Fn.__ftello_unlocked.b3 v m).blockStep image=.next (block 4 Fn.__ftello_unlocked.b4 w m) ∧
      Live c w ∧ word w 0=word v 0 := by
  change (Value.get 64 v[0]).msb=false at pos
  rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b3_eval]
  simp only [BitVec.and_self,Refine.testFlags_SF,pos,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,
    Thread.enter_of_func lookup,Fn.__ftello_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩

theorem readEnd {c v m} (r : Live c v) (file : FileAccess m (fp c)) :
    ∃ w, (block 4 Fn.__ftello_unlocked.b4 v m).blockStep image=.next
      (if field m (fp c) 16 64=0 then block 8 Fn.__ftello_unlocked.b8 w m else block 5 Fn.__ftello_unlocked.b5 w m) ∧
      Live c w ∧ word w 0=word v 0 ∧ word w 1=field m (fp c) 16 64 := by
  have ptr : Value.get 64 v[3]=fp c := r.file
  have rd := file.readAt 16 8 (by decide) (by decide)
  change Readable m (fp c+16) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b4_eval,ptr,ite_eq_left rd]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+16) 64=0 then _ else _)=
    .next (if memLoad m (fp c+16) 64=0 then block 8 Fn.__ftello_unlocked.b8 w m else block 5 Fn.__ftello_unlocked.b5 w m) ∧ _
  by_cases empty : memLoad m (fp c+16) 64=0
  all_goals
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__ftello_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩

theorem writeBase {c v m} (r : Live c v) (file : FileAccess m (fp c)) :
    ∃ w, (block 8 Fn.__ftello_unlocked.b8 v m).blockStep image=.next
      (if field m (fp c) 56 64=0 then block 6 Fn.__ftello_unlocked.b6 w m else block 9 Fn.__ftello_unlocked.b9 w m) ∧
      Live c w ∧ word w 0=word v 0 ∧ word w 1=field m (fp c) 56 64 := by
  have ptr : Value.get 64 v[3]=fp c := r.file
  have rd := file.readAt 56 8 (by decide) (by decide)
  change Readable m (fp c+56) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b8_eval,ptr,ite_eq_left rd]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+56) 64=0 then _ else _)=
    .next (if memLoad m (fp c+56) 64=0 then block 6 Fn.__ftello_unlocked.b6 w m else block 9 Fn.__ftello_unlocked.b9 w m) ∧ _
  by_cases empty : memLoad m (fp c+56) 64=0
  all_goals
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__ftello_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩

theorem adjustRead {c v m} (r : Live c v) (file : FileAccess m (fp c)) (base : word v 1=field m (fp c) 16 64) :
    ∃ w, (block 5 Fn.__ftello_unlocked.b5 v m).blockStep image=.next (block 6 Fn.__ftello_unlocked.b6 w m) ∧
      Live c w ∧ word w 0=word v 0+(field m (fp c) 8 64-field m (fp c) 16 64) := by
  have ptr : Value.get 64 v[3]=fp c := r.file
  have rd := file.readAt 8 8 (by decide) (by decide)
  change Readable m (fp c+8) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b5_eval,ptr,ite_eq_left rd]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__ftello_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  exact ⟨⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,by rw [←base]; rfl⟩

theorem adjustWrite {c v m} (r : Live c v) (file : FileAccess m (fp c)) (base : word v 1=field m (fp c) 56 64) :
    ∃ w, (block 9 Fn.__ftello_unlocked.b9 v m).blockStep image=.next (block 6 Fn.__ftello_unlocked.b6 w m) ∧
      Live c w ∧ word w 0=word v 0+(field m (fp c) 40 64-field m (fp c) 56 64) := by
  have ptr : Value.get 64 v[3]=fp c := r.file
  have rd := file.readAt 40 8 (by decide) (by decide)
  change Readable m (fp c+40) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b9_eval,ptr,ite_eq_left rd]
  simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__ftello_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  refine ⟨?_,?step,?_⟩
  case step => rfl
  exact ⟨⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,by rw [←base]; rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.Ftell
