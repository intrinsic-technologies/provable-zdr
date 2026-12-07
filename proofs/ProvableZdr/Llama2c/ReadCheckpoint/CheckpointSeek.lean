import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img.Fn.read_checkpoint

/-- Block 14 stores the group size in GS and seeks the checkpoint to EOF. -/
theorem checkpointSeekWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (rd : Readable m (word v 4+28) 4)
    (gs : Writable Img.code m 0x417324 4) (wr : Writable Img.code m (word v 4-8) 8)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (ready : ∀ args, FseekArgs v args → ∃ a : Fseek.Activation,
      a.caller = ⟨args,memStore (memStore m (0x417324 : Ptr) (memLoad m (word v 4+28) 32)) (word v 4-8) (0x40206f : Ptr)⟩ ∧ Fseek.Public.Timer.Ready a ∧
      ∀ o rs, Fseek.Public.Timer.spec.post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 15 (b15 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + (80 + (b+1))) acc (block 14 (b14 Img.place_read_checkpoint) v m s) := by
  obtain ⟨args,call,shape⟩ := fseekCall v m s rd gs wr
  obtain ⟨a,caller,h,next⟩ := ready args shape
  have holds : a.caller.Holds args (memStore (memStore m (0x417324 : Ptr) (memLoad m (word v 4+28) 32)) (word v 4-8) (0x40206f : Ptr)) := caller ▸ ⟨rfl,rfl⟩
  obtain ⟨u,enter,run⟩ := Fseek.Public.Timer.budget 0 a _ _ (Nat.le_refl _) ⟨holds,h⟩ (frames 15 0x40206f s)
  rw [enter] at call
  have pc : a.caller.ret = 0x40206f := by
    rw [caller]; change memLoad _ (word args 4) 64 = _
    rw [shape.2.2.2.1]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ ((writable_memStore_iff _).mpr wr)
  have task' := taskStore (taskStore task (0x417324 : Ptr) (memLoad m (word v 4+28) 32)) (word v 4-8) (0x40206f : Ptr)
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have tail := Calls.resumeOrStop (Q:=Q) (b:=b) (run K L tid task'.current task'.alone α obs acc)
    (stored ▸ task') (fun o rs post after_ =>
      ⟨_,retTo (i:=15) (by rfl) (post.1.1.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)),
        next o rs post after_⟩)
    (fun _ _ _ imp => imp.elim) (fun _ _ _ imp => imp.elim)
  have path := StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup call
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 14 _ lookup rfl) path tail).mono
    (Nat.add_le_add_right (by decide : max 1 ((counts 14).length - 0) ≤ 64) _)

theorem checkpointSeek {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (rd : Readable m (word v 4+28) 4)
    (gs : Writable Img.code m 0x417324 4) (wr : Writable Img.code m (word v 4-8) 8)
    (ready : ∀ args, FseekArgs v args → ∃ a : Fseek.Activation,
      a.caller = ⟨args,memStore (memStore m (0x417324 : Ptr) (memLoad m (word v 4+28) 32)) (word v 4-8) (0x40206f : Ptr)⟩ ∧ Fseek.Public.Timer.Ready a)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ args (a : Fseek.Activation) o rs, FseekArgs v args →
      a.caller = (⟨args,memStore (memStore m (0x417324 : Ptr) (memLoad m (word v 4+28) 32)) (word v 4-8) (0x40206f : Ptr)⟩ : Call) →
      Fseek.Public.Timer.spec.post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 15 (b15 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + (80 + (b+1))) acc (block 14 (b14 Img.place_read_checkpoint) v m s) := by
  apply checkpointSeekWith obs acc s task rd gs wr
  intro args shape
  obtain ⟨a,caller,h⟩ := ready args shape
  exact ⟨a,caller,h,fun o rs => next args a o rs shape caller⟩

end ProvableZdr.Llama2c.ReadCheckpoint
