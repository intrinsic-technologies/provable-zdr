import ProvableZdr.Llama2c.ReadCheckpoint.SeekOutcome
import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Timer
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillKernel

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

theorem OffsetFrame.timers {k m} (times : TimersExpired k m) : OffsetFrame k m := by
  refine ⟨times.memory.2.2.1,(expiredFileFrame times).1,congrArg (·.getD {}) times.memory.1,?_⟩
  intro sys
  induction times with
  | refl => exact sys
  | expire tm hf ht hs _ ih => exact ih (sys.expiredKernel tm hf ht hs)

private theorem phaseSys {k m t} (sys : HeapSys k) (phase : PhaseChanged k m t)
    (cur : k.current = some t) : HeapSys m := by
  obtain ⟨mem,ready,process⟩ := phaseSame phase cur
  exact mem.heapSys sys (ready sys.ready) process

/-- The position of fd 3 and the kernel frame after a real SEEK_END reply.
    Its pre-issue and post-reply expiry histories may both be nonempty. -/
theorem timerSeekEnd {a mid rs} (post : Seek.Timer.Post a mid rs) (mode : (word a.caller.args 2).setWidth 32 = 2) :
    OffsetFrame a.caller.mem mid.store ∧ ∃ d : Seek.Description mid.store,
      d.file.file = a.desc.file.file ∧ d.file.openFile.offset = a.desc.size ∧ d.size = a.desc.size := by
  obtain ⟨_,space,_,before,tid,args,start,elapsed,phase,cur,_,_,_,_,wh,_,_,resumed,back,late⟩ := post
  rw [mode] at wh; change args.arg3 = 2 at wh
  rw [wh] at back
  let d := (Seek.Timer.afterExpiry a.desc elapsed).afterPhase phase cur
  change PhaseChanged (Seek.resulting d 2) resumed tid at back
  have active := (Seek.resultingMemory d 2).1.trans (phase.current.trans cur)
  let returned := (descEnd d).afterPhase back active
  refine ⟨?_,Seek.Timer.afterExpiry returned late,rfl,rfl,rfl⟩
  have first := OffsetFrame.timers elapsed
  have last := OffsetFrame.timers late
  refine ⟨last.current.trans (back.current.trans ((Seek.resultingMemory d 2).1.trans (phase.current.trans first.current))),
    last.files.trans ((congrArg KernelData.fileSystem back.eq_tasks).trans
      ((congrArg KernelData.fileSystem phase.eq_tasks).trans first.files)),congrArg (·.getD {}) space,?_⟩
  intro sys
  have live := phaseSys (first.sys sys) phase cur
  let next := before.external.setOpenFileOffset d.file.entry.openFileId d.file.openFile d.size
  have kept : SameMem before.external next := ⟨rfl,rfl,rfl⟩
  have kernel : HeapSys next := kept.heapSys live ⟨live.ready.quiet,
    noKvm_setOpenFileOffset live.ready.kvm _ _ _ (fun obj => by rw [d.file.targetIsFile]; intro eq; cases eq),
    live.ready.noHandler⟩ rfl
  exact last.sys (phaseSys kernel back active)

set_option maxRecDepth 8192 in
/-- Recover the FILE, cleared read window, and selected EOF descriptor after
    the real fseek returns to the reader, including timer delivery at its RET. -/
theorem timerSeekReturn {a o rs} (ready : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs)
    (sys : HeapSys a.snapshot) :
    FileRep o.store (Fseek.fp a.caller) .checkpoint ∧ field o.store (Fseek.fp a.caller) 16 64 = 0 ∧
    Memory.space o.store = Memory.space a.caller.mem ∧ HeapSys o.store ∧
    ∃ d : Seek.Description o.store, d.file.file = a.desc.file.file ∧ d.file.openFile.offset = a.desc.size ∧ d.size = a.desc.size := by
  obtain ⟨_,_,core,tail,_,_,v,inner,eq,mid,child,cb,elapsed⟩ := post
  have h := ready.core tail
  obtain ⟨kernel,d,id,pos,len⟩ := timerSeekEnd cb (child.mode.trans h.whence)
  have sp := cb.2.1
  have bk := cb.2.2.1
  change mid.store.currentSpace? = inner.mem.currentSpace? at sp
  change mid.store.backing = inner.mem.backing at bk
  rw [child.memory] at sp bk
  have view := congrArg (fun sp : Option AddressSpace => sp.getD {}) sp
  have stream := (seekLinkedFile h.entry h.rep).ofFields view (fun _ _ _ => Musl.memLoad_of_memory sp bk _ _)
  have access := WriteRequest.fileAccessOfSpace h.entry.file (view.trans (Fseek.linkedFrame core).space)
  have file := Fseek.streamFinal stream access
  have last := (Fseek.finalReadWindow access).2
  have after := OffsetFrame.timers elapsed
  have fieldEq (off bits : Nat) : field o.store (Fseek.fp core) off bits =
      field (Fseek.final core mid.store) (Fseek.fp core) off bits :=
    Musl.memLoad_of_memory elapsed.memory.1 elapsed.memory.2.1 _ _
  have writes : KeptBytes mid.store (Fseek.final core mid.store) _ :=
    (KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
      (KeptBytes.store _ (Fseek.fp core+8) (0 : BitVec 128))
  have baseView : Memory.space core.mem = Memory.space a.caller.mem := tail.memory ▸ (Fflush.pushFrame a.caller).space
  have wholeView := after.view.trans ((Fseek.Timer.afterSeek h child cb).2.2.2.trans baseView)
  rw [← show Fseek.fp core = Fseek.fp a.caller from tail.file]
  refine ⟨file.ofFields after.view (fun off bits _ => fieldEq off bits),(fieldEq 16 64).trans last,wholeView,
    after.sys ((kernel.sys (show HeapSys inner.mem from (show inner.mem = a.snapshot from eq) ▸ sys)).of_kept writes),?_⟩
  obtain ⟨e,id',pos',len'⟩ := seekDescriptionKept d writes
  have transport {k m : KernelData} (eq : m = k) (desc : Seek.Description k) :
      (Ftell.transport eq desc).file.file = desc.file.file ∧ (Ftell.transport eq desc).size = desc.size := by
    cases eq; exact ⟨rfl,rfl⟩
  have same := transport eq a.desc
  exact ⟨Seek.Timer.afterExpiry e elapsed,id'.trans (id.trans same.1),pos'.trans (pos.trans same.2),len'.trans (len.trans same.2)⟩

end ProvableZdr.Llama2c.ReadCheckpoint
