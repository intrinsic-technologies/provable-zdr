import ProvableZdr.Llama2c.Musl.Stdio.FflushWriter

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev failed (m : KernelData) (p : Ptr) := field m p 40 64=0

theorem writerTest {c v m} (r : Registers c v) (file : FileAccess m (fp c)) :
    ∃ w, (block 4 Fn.fflush.b4 v m).blockStep image=.next
      (if failed m (fp c) then block 34 Fn.fflush.b34 w m else block 5 Fn.fflush.b5 w m) ∧ Registers c w := by
  have pos := file.readAt 40 8 (by decide) (by decide)
  have ptr : Value.get 64 v[3]=fp c := r.pointer
  change Readable m (fp c+40) 8 at pos
  rw [Thread.blockStep_enter lookup,Fn.fflush.b4_eval,ptr,ite_eq_left pos]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+40) 64=0 then _ else _)=
    .next (if memLoad m (fp c+40) 64=0 then block 34 Fn.fflush.b34 w m else block 5 Fn.fflush.b5 w m) ∧ Registers c w
  by_cases zero : memLoad m (fp c+40) 64=0
  all_goals
    first | simp only [ite_eq_left zero] | simp only [ite_eq_right zero]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.pointer,r.unlocked⟩

theorem errorReturn {c v m} (r : Registers c v) (e : ExitFrame c m) :
    ∃ o, ExecWithin image 9 (block 34 Fn.fflush.b34 v m) o ∧ c.Returns o ∧ word o.values 0=0xffffffff ∧ o.store=m := by
  have bp : Value.get 64 v[5]=0 := r.unlocked
  have test : ∃ w, (block 34 Fn.fflush.b34 v m).blockStep image=.next (block 35 Fn.fflush.b35 w m) ∧ Kept c w := by
    rw [Thread.blockStep_enter lookup,Fn.fflush.b34_eval]
    simp only [bp,BitVec.and_self,Refine.testFlags_ZF]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩⟩
  obtain ⟨w,go,k⟩ := test
  have set : ∃ x, (block 35 Fn.fflush.b35 w m).blockStep image=.next (block 9 Fn.fflush.b9 x m) ∧ Kept c x ∧ word x 5=0xffffffff := by
    rw [Thread.blockStep_enter lookup,Fn.fflush.b35_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨k.sp,k.r13,k.r14,k.r15,k.ctrl⟩,rfl⟩
  obtain ⟨x,next,kx,value⟩ := set
  obtain ⟨o,ep,abi,result,store⟩ := finish kx e
  exact ⟨o,((StepsLe.blockAt lookup go (by decide : max 1 (Fn.fflush.counts 34).length≤2)).trans
    (StepsLe.blockAt lookup next (by decide : max 1 (Fn.fflush.counts 35).length≤2))).exec ep,abi,by rw [result,value]; rfl,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
