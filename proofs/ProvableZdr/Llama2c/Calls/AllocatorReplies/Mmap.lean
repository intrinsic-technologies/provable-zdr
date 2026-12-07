import ProvableZdr.Llama2c.Calls.AllocatorReplies.Updates
import ProvableZdr.Mallocng.Reply

namespace ProvableZdr.Llama2c.Calls.AllocatorReplies
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM

/-- Every accepted mallocng anonymous mmap, including MAP_FIXED failure after
    removal. Fresh pages have the requested nonexecutable permissions. -/
theorem mmap {k dest : KernelData} {task sp raw answers cpu val ckpt}
    (cur : k.currentTask?=some task) (sel : k.currentSpace?=some sp) (clean : NoKvm k)
    (args : Mallocng.HeapMmapArgs raw) (facts : SpaceFacts ckpt k)
    (ran : Syscalls.execute k Mmap.number raw answers cpu=.ok ⟨.returns val,dest,[]⟩) :
    Update ckpt k dest ∧ (Basic.Space.FilesApart k → Basic.Space.FilesApart dest) := by
  have found : k.space? task.space=some sp := by simpa only [KernelData.currentSpace?,cur,Option.bind_some] using sel
  have src : Memory.space k=sp := by simp [Memory.space,sel]
  have ok : Basic.Space.RegionsOk sp := src ▸ facts.ordered
  let a := Mmap.Arguments.decode raw
  rcases Basic.Space.mmapAnon_every k task sp raw answers cpu cur sel clean args.2.1 with ⟨_,bad⟩|⟨ch,done_⟩
  · rw [ran] at bad; contradiction
  rw [ran] at done_
  cases done_
  refine ⟨?_,fun apart => (Basic.Space.mmapAnon_effect cur found ok a ch args.2.1 facts.allocated apart).2⟩
  obtain ⟨_,_,sharing,down⟩ := Basic.Space.anon_flags args.2.1
  have nx : a.permissions.execute=false := by
    change (protectionPermissions raw.arg3).execute=false
    rcases args.1 with h|h <;> rw [h] <;> decide
  unfold Mmap.effect
  split
  · exact Update.refl facts
  cases ch with
  | failed err allowed =>
    simp only [Mmap.Choice.resolve,Effect.returning]
    split
    · exact splitUpdate cur found facts _ _
    · exact Update.refl facts
  | failedAfterUnmap err fixed bad =>
    simp only [Mmap.Choice.resolve]
    split
    · exact Update.refl facts
    · exact unmapUpdate cur found facts _ _
  | allocated addr =>
    simp only [Mmap.Choice.resolve]
    split
    · exact Update.refl facts
    · simp only [Mmap.install,sharing,down,Bool.false_eq_true,ite_false,Effect.returning]
      exact freshUpdate cur found facts _ _ _ nx

end ProvableZdr.Llama2c.Calls.AllocatorReplies
