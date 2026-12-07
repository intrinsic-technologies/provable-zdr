import ProvableZdr.Llama2c.ReadCheckpoint.Run
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile
import ProvableZdr.Llama2c.ReadCheckpoint.Lift

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img.Fn.read_checkpoint

private noncomputable abbrev mapFile := relax Mmap.MmapFile.timerFileSpec

/-- The six mmap arguments are those installed at the actual call in block 19. -/
theorem checkpointMapCallWith {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (len : Readable m (word v 13) 8) (wr : Writable Img.code m (word v 4-8) 8)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (ready : ∀ args, MmapArgs v m args → ∃ a : Mmap.MmapFile.Activation,
      a.caller = ⟨args,memStore m (word v 4-8) (0x4020b6 : Ptr)⟩ ∧ Mmap.MmapFile.ReadyWith a True ∧
      ∀ o rs, Mmap.MmapFile.timerFileSpec.post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 20 (b20 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + (callsBudget Img.image "__mmap" mapFile 0 + (b+1))) acc (block 19 (b19 Img.place_read_checkpoint) v m s) := by
  obtain ⟨args,call,shape⟩ := mmapCall v m s len wr
  obtain ⟨a,caller,h,next⟩ := ready args shape
  have holds : a.caller.Holds args (memStore m (word v 4-8) (0x4020b6 : Ptr)) := caller ▸ ⟨rfl,rfl⟩
  obtain ⟨u,enter,run⟩ := Calls.budget (relax_satisfies Mmap.MmapFile.mmapFileTimer_satisfies) 0 a _ _ (Nat.le_refl _) ⟨holds,h⟩ (frames 20 0x4020b6 s)
  rw [enter] at call
  have pc : a.caller.ret = 0x4020b6 := by
    rw [caller]; change memLoad _ (word args 4) 64 = _
    rw [shape.2.2.2.2.2.2.1]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr
  have task' := taskStore task (word v 4-8) (0x4020b6 : Ptr)
  have stored := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr enter)
  have tail := Calls.resumeOrStop (S:=mapFile) (c:=a) (Q:=Q) (b:=b) (run K L tid task'.current task'.alone α obs acc)
    (stored ▸ task') (fun o rs post after_ => by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,abi,_⟩ := id post
      exact ⟨_,retTo (i:=20) (by rfl) (abi.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)),
        next o rs post after_⟩)
    (fun _ _ _ imp => imp.elim) (fun _ _ _ imp => imp.elim)
  have path := StepsN.of_blockStep (F:=ir Img.place_read_checkpoint) lookup call
  exact (CallsInvariant.steps (fun loc => loc "read_checkpoint" _ 19 _ lookup rfl) path tail).mono
    (Nat.add_le_add_right (by decide : max 1 ((counts 19).length - 0) ≤ 64) _)

theorem checkpointMapCall {K : Knows} {L : Lifting Img.image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (s : List (Frame KernelData))
    {v m} (task : CallsTaskEntry m tid) (len : Readable m (word v 13) 8) (wr : Writable Img.code m (word v 4-8) 8)
    (ready : ∀ args, MmapArgs v m args → ∃ a : Mmap.MmapFile.Activation,
      a.caller = ⟨args,memStore m (word v 4-8) (0x4020b6 : Ptr)⟩ ∧ Mmap.MmapFile.ReadyWith a True)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (next : ∀ args (a : Mmap.MmapFile.Activation) o rs, MmapArgs v m args →
      a.caller = (⟨args,memStore m (word v 4-8) (0x4020b6 : Ptr)⟩ : Call) →
      Mmap.MmapFile.timerFileSpec.post a o rs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q b (acc ++ callsObserved obs rs) (block 20 (b20 Img.place_read_checkpoint) o.values o.store s)) :
    CallsSegment L tid obs Q (64 + (callsBudget Img.image "__mmap" mapFile 0 + (b+1))) acc (block 19 (b19 Img.place_read_checkpoint) v m s) := by
  apply checkpointMapCallWith obs acc s task len wr
  intro args shape
  obtain ⟨a,caller,h⟩ := ready args shape
  exact ⟨a,caller,h,fun o rs => next args a o rs shape caller⟩

end ProvableZdr.Llama2c.ReadCheckpoint
