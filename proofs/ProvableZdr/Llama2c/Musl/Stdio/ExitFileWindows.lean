import ProvableZdr.Llama2c.Musl.Stdio.ExitFileEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev drained (m : KernelData) (p : Ptr) := field m p 40 64=field m p 56 64
abbrev consumed (m : KernelData) (p : Ptr) := field m p 8 64=field m p 16 64

theorem writeTest {c v m} (r : Live c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.close_file.b2 v m s).blockStep image=.next
      (if drained m (fp c) then block 4 Fn.close_file.b4 w m s else block 3 Fn.close_file.b3 w m s) ∧ Live c w := by
  have base := file.readAt 56 8 (by decide) (by decide)
  have pos := file.readAt 40 8 (by decide) (by decide)
  have ptr : Value.get 64 v[3]=fp c := r.pointer
  change Readable m (fp c+56) 8 at base
  change Readable m (fp c+40) 8 at pos
  rw [Thread.blockStep_enter lookup,Fn.close_file.b2_eval,ptr,ite_eq_left base,ite_eq_left pos]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+40) 64=memLoad m (fp c+56) 64 then _ else _)=
    .next (if memLoad m (fp c+40) 64=memLoad m (fp c+56) 64 then block 4 Fn.close_file.b4 w m s else block 3 Fn.close_file.b3 w m s) ∧ Live c w
  by_cases empty : memLoad m (fp c+40) 64=memLoad m (fp c+56) 64
  all_goals
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.close_file.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨r.sp,r.pointer,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩

set_option maxHeartbeats 650000 in
theorem readTest {c v m} (r : Live c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 4 Fn.close_file.b4 v m s).blockStep image=.next
      (if consumed m (fp c) then block 8 Fn.close_file.b8 w m s else block 5 Fn.close_file.b5 w m s) ∧
      Live c w ∧ word w 6=field m (fp c) 8 64 ∧ word w 0=field m (fp c) 16 64 := by
  have pos := file.readAt 8 8 (by decide) (by decide)
  have end_ := file.readAt 16 8 (by decide) (by decide)
  have ptr : Value.get 64 v[3]=fp c := r.pointer
  change Readable m (fp c+8) 8 at pos
  change Readable m (fp c+16) 8 at end_
  rw [Thread.blockStep_enter lookup,Fn.close_file.b4_eval,ptr,ite_eq_left pos,ite_eq_left end_]
  simp only [cmpSpec_ZF,beq_iff_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if memLoad m (fp c+8) 64=memLoad m (fp c+16) 64 then _ else _)=
    .next (if memLoad m (fp c+8) 64=memLoad m (fp c+16) 64 then block 8 Fn.close_file.b8 w m s else block 5 Fn.close_file.b5 w m s) ∧ Live c w ∧ word w 6=field m (fp c) 8 64 ∧ word w 0=field m (fp c) 16 64
  by_cases empty : memLoad m (fp c+8) 64=memLoad m (fp c+16) 64
  all_goals
    first | simp only [ite_eq_left empty] | simp only [ite_eq_right empty]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.close_file.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨⟨r.sp,r.pointer,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
