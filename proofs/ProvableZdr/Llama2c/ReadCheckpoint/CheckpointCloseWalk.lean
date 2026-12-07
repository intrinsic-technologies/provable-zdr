import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.Musl.Stdio.FcloseTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img.Fn.read_checkpoint

/-- Block 16 stores the file size and closes the sole heap FILE. -/
theorem checkpointCloseWalkWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {lim cost : Nat} (free : CallsBudgetAt Img.image "free" (Mallocng.freeSpec (FileHeap.rule tid)) lim cost)
    {v m} (sizeSlot : Writable Img.code m (word v 13) 8) (task : CallsTaskEntry m tid) (wr : Writable Img.code m (word v 4-8) 8)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (ready : ∀ args, FileArgs v args → ∃ a : Fclose.Context,
      a.caller = ⟨args,memStore (memStore m (word v 13) (word v 0)) (word v 4-8) (0x402083 : Ptr)⟩ ∧ Fclose.Timer.Ready a ∧
      ∀ o rs, (Fclose.Timer.spec tid).post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 17 (b17 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + ((cost+135) + (b+1))) acc (block 16 (b16 Img.place_read_checkpoint) v m s) := by
  obtain ⟨args,call,shape⟩ := fcloseCall v m s sizeSlot wr
  obtain ⟨a,caller,h,next⟩ := ready args shape
  have holds : a.caller.Holds args (memStore (memStore m (word v 13) (word v 0)) (word v 4-8) (0x402083 : Ptr)) := caller ▸ ⟨rfl,rfl⟩
  have task' := taskStore (taskStore task (word v 13) (word v 0)) (word v 4-8) (0x402083 : Ptr)
  have current : a.caller.mem.current=some tid := caller ▸ task'.current
  obtain ⟨u,enter,run⟩ := Fclose.Timer.budget free a _ _ (Nat.zero_le lim) ⟨holds,current,h⟩ (frames 17 0x402083 s)
  rw [enter] at call
  have pc : a.caller.ret = 0x402083 := by
    rw [caller]; change memLoad _ (word args 4) 64 = _
    rw [shape.2.1]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ ((writable_memStore_iff _).mpr wr)
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have tail : CallsSegment L tid obs Q ((cost+135)+(b+1)) acc u := by
    apply (Calls.taskAtEnd (run K L tid task'.current task'.alone α obs acc) (stored ▸ task')).thenNext
    rintro _ state ⟨end_,alone⟩
    rcases end_ with ⟨F,o,rs,hf,last,stk,out,post,rfl⟩ | ⟨_,_,impossible,_⟩
    · have returning : ReturnThread Img.image (frames 17 0x402083 s) o state := ⟨F,hf,last,stk,out⟩
      have store := body_eval_store Img.image.code state.cursor.body state.cursor.scope state.cursor.store o.store
        (congrArg transferStore out)
      have after_ : CallsTaskEntry o.store tid := by rw [store]; exact alone.of_tasks rfl rfl
      exact .step (returning.step.trans (retTo (i:=17) (by rfl) (post.1.1.trans
        (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)))) (next o rs post after_)
    · exact impossible.elim
  have path := StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup call
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 16 _ lookup rfl) path tail).mono
    (Nat.add_le_add_right (by decide : max 1 ((counts 16).length - 0) ≤ 64) _)

theorem TimerReader.checkpointClose {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {lim cost : Nat} (free : CallsBudgetAt Img.image "free" (Mallocng.freeSpec (FileHeap.rule tid)) lim cost)
    {v m} (sizeSlot : Writable Img.code m (word v 13) 8) (task : CallsTaskEntry m tid) (wr : Writable Img.code m (word v 4-8) 8)
    (ready : ∀ args, FileArgs v args → ∃ a : Fclose.Context,
      a.caller = ⟨args,memStore (memStore m (word v 13) (word v 0)) (word v 4-8) (0x402083 : Ptr)⟩ ∧ Fclose.Timer.Ready a)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ args (a : Fclose.Context) o rs, FileArgs v args →
      a.caller = (⟨args,memStore (memStore m (word v 13) (word v 0)) (word v 4-8) (0x402083 : Ptr)⟩ : Call) →
      (Fclose.Timer.spec tid).post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 17 (b17 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + ((cost+135) + (b+1))) acc (block 16 (b16 Img.place_read_checkpoint) v m s) := by
  apply checkpointCloseWalkWith obs acc s free sizeSlot task wr
  intro args shape
  obtain ⟨a,caller,h⟩ := ready args shape
  exact ⟨a,caller,h,fun o rs => next args a o rs shape caller⟩

end ProvableZdr.Llama2c.ReadCheckpoint
