import ProvableZdr.Llama2c.Musl.Stdio.FflushEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev drained (m : KernelData) (p : Ptr) := field m p 40 64=field m p 56 64
abbrev consumed (m : KernelData) (p : Ptr) := field m p 8 64=field m p 16 64

theorem writeTest {c v m} (r : Registers c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.fflush.b2 v m s).blockStep image=.next
      (if drained m (fp c) then block 5 Fn.fflush.b5 w m s else block 3 Fn.fflush.b3 w m s) ∧ Registers c w := by
  have base := file.readAt 56 8 (by decide) (by decide)
  have pos := file.readAt 40 8 (by decide) (by decide)
  have ptr : Value.get 64 v[3]=fp c := r.pointer
  change Readable m (fp c+56) 8 at base
  change Readable m (fp c+40) 8 at pos
  rw [Thread.blockStep_enter lookup,Fn.fflush.b2_eval,ptr,ite_eq_left base,ite_eq_left pos]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+40) 64=memLoad m (fp c+56) 64 then _ else _)=
    .next (if memLoad m (fp c+40) 64=memLoad m (fp c+56) 64 then block 5 Fn.fflush.b5 w m s else block 3 Fn.fflush.b3 w m s) ∧ Registers c w
  by_cases empty : memLoad m (fp c+40) 64=memLoad m (fp c+56) 64
  all_goals
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.pointer,r.unlocked⟩

set_option maxHeartbeats 650000 in
theorem readTest {c v m} (r : Registers c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 5 Fn.fflush.b5 v m s).blockStep image=.next
      (if consumed m (fp c) then block 7 Fn.fflush.b7 w m s else block 6 Fn.fflush.b6 w m s) ∧
      Registers c w ∧ word w 6=field m (fp c) 8 64 ∧ word w 0=field m (fp c) 16 64 := by
  have pos := file.readAt 8 8 (by decide) (by decide)
  have end_ := file.readAt 16 8 (by decide) (by decide)
  have ptr : Value.get 64 v[3]=fp c := r.pointer
  change Readable m (fp c+8) 8 at pos
  change Readable m (fp c+16) 8 at end_
  rw [Thread.blockStep_enter lookup,Fn.fflush.b5_eval,ptr,ite_eq_left pos,ite_eq_left end_]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+8) 64=memLoad m (fp c+16) 64 then _ else _)=
    .next (if memLoad m (fp c+8) 64=memLoad m (fp c+16) 64 then block 7 Fn.fflush.b7 w m s else block 6 Fn.fflush.b6 w m s) ∧ Registers c w ∧ word w 6=field m (fp c) 8 64 ∧ word w 0=field m (fp c) 16 64
  by_cases empty : memLoad m (fp c+8) 64=memLoad m (fp c+16) 64
  all_goals
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩,r.pointer,r.unlocked⟩,rfl,rfl⟩

abbrev clearWrites (p : Ptr) : List Range := [(p+56,8),(p+32,16),(p+8,16)]
abbrev cleared (m : KernelData) (p : Ptr) := memStore (memStore (memStore m (p+56) (0 : Ptr)) (p+32) (0 : BitVec 128)) (p+8) (0 : BitVec 128)

theorem clearFrame (m : KernelData) (p : Ptr) : KeptBytes m (cleared m p) (clearWrites p) :=
  ((KeptBytes.store m (p+56) (0 : Ptr)).trans (KeptBytes.store _ (p+32) (0 : BitVec 128))).trans (KeptBytes.store _ (p+8) (0 : BitVec 128))

/-- The successful flush sets both read pointers and all three write
pointers to zero and skips the unlock call. -/
theorem clear {c v m} (r : Registers c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 7 (block 7 Fn.fflush.b7 v m s) (block 9 Fn.fflush.b9 w (cleared m (fp c)) s) ∧ Kept c w ∧ word w 5=0 := by
  have ptr : Value.get 64 v[3]=fp c := r.pointer
  have bp : Value.get 64 v[5]=0 := r.unlocked
  have first : ∃ w, (block 7 Fn.fflush.b7 v m s).blockStep image=.next (block 8 Fn.fflush.b8 w (cleared m (fp c)) s) ∧ Kept c w := by
    rw [Thread.blockStep_enter lookup,Fn.fflush.b7_eval,ptr]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (file.writeAt 56 8 (by decide) (by decide)),ite_eq_left (file.writeAt 32 16 (by decide) (by decide)),
      ite_eq_left (file.writeAt 8 16 (by decide) (by decide))]
    simp only [bp,BitVec.and_self,Refine.testFlags_ZF]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩⟩
  obtain ⟨w,step,k⟩ := first
  have zero : ∃ x, (block 8 Fn.fflush.b8 w (cleared m (fp c)) s).blockStep image=.next (block 9 Fn.fflush.b9 x (cleared m (fp c)) s) ∧ Kept c x ∧ word x 5=0 := by
    rw [Thread.blockStep_enter lookup,Fn.fflush.b8_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨k.sp,k.r13,k.r14,k.r15,k.ctrl⟩,rfl⟩
  obtain ⟨x,go,k,rax⟩ := zero
  exact ⟨x,(StepsLe.blockAt lookup step (by decide : max 1 (Fn.fflush.counts 7).length≤6)).trans
    (StepsLe.blockAt lookup go (by decide : max 1 (Fn.fflush.counts 8).length≤1)),k,rax⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
