import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.Musl.Stdio.FtellTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img.Fn.read_checkpoint

/-- Block 15 measures the stream at its actual post-SEEK_END offset. -/
theorem checkpointTellWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (wr : Writable Img.code m (word v 4-8) 8)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (ready : ∀ args, FileArgs v args → ∃ a : Ftell.Activation,
      a.caller = ⟨args,memStore m (word v 4-8) (0x402077 : Ptr)⟩ ∧ Ftell.Public.Timer.Ready a ∧
      ∀ o rs, Ftell.Public.Timer.spec.post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 16 (b16 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + (58 + (b+1))) acc (block 15 (b15 Img.place_read_checkpoint) v m s) := by
  obtain ⟨args,call,shape⟩ := ftellCall v m s wr
  obtain ⟨a,caller,h,next⟩ := ready args shape
  have holds : a.caller.Holds args (memStore m (word v 4-8) (0x402077 : Ptr)) := caller ▸ ⟨rfl,rfl⟩
  obtain ⟨u,enter,run⟩ := Ftell.Public.Timer.budget 0 a _ _ (Nat.le_refl _) ⟨holds,h⟩ (frames 16 0x402077 s)
  rw [enter] at call
  have pc : a.caller.ret = 0x402077 := by
    rw [caller]; change memLoad _ (word args 4) 64 = _
    rw [shape.2.1]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have task' := taskStore task (word v 4-8) (0x402077 : Ptr)
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have tail := Calls.resumeOrStop (Q:=Q) (b:=b) (run K L tid task'.current task'.alone α obs acc)
    (stored ▸ task') (fun o rs post after_ =>
      ⟨_,retTo (i:=16) (by rfl) (post.1.1.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)),
        next o rs post after_⟩)
    (fun _ _ _ imp => imp.elim) (fun _ _ _ imp => imp.elim)
  have path := StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup call
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 15 _ lookup rfl) path tail).mono
    (Nat.add_le_add_right (by decide : max 1 ((counts 15).length - 0) ≤ 64) _)

theorem checkpointTell {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (wr : Writable Img.code m (word v 4-8) 8)
    (ready : ∀ args, FileArgs v args → ∃ a : Ftell.Activation,
      a.caller = ⟨args,memStore m (word v 4-8) (0x402077 : Ptr)⟩ ∧ Ftell.Public.Timer.Ready a)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ args (a : Ftell.Activation) o rs, FileArgs v args →
      a.caller = (⟨args,memStore m (word v 4-8) (0x402077 : Ptr)⟩ : Call) →
      Ftell.Public.Timer.spec.post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 16 (b16 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + (58 + (b+1))) acc (block 15 (b15 Img.place_read_checkpoint) v m s) := by
  apply checkpointTellWith obs acc s task wr
  intro args shape
  obtain ⟨a,caller,h⟩ := ready args shape
  exact ⟨a,caller,h,fun o rs => next args a o rs shape caller⟩

end ProvableZdr.Llama2c.ReadCheckpoint
