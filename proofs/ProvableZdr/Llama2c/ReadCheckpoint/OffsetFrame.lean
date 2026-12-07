import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public
import ProvableZdr.Llama2c.Musl.Stdio.FtellPublic
import ProvableZdr.Llama2c.Calls.OpenReply

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- The kernel state needed to carry HeapHere across a descriptor-offset update. -/
structure OffsetFrame (k m : KernelData) : Prop where
  current : m.current=k.current
  files : m.fileSystem=k.fileSystem
  view : Memory.space m=Memory.space k
  sys : HeapSys k → HeapSys m

namespace OffsetFrame

theorem kept {k m ws} (fr : KeptBytes k m ws) : OffsetFrame k m := by
  obtain ⟨_,eq⟩ := fr.eq
  exact ⟨by rw [eq],by rw [eq],fr.space,fun s => s.of_kept fr⟩

theorem trans {k m n} (old : OffsetFrame k m) (new_ : OffsetFrame m n) : OffsetFrame k n :=
  ⟨new_.current.trans old.current,new_.files.trans old.files,new_.view.trans old.view,fun s => new_.sys (old.sys s)⟩

private theorem sysPhase {k m t} (sys : HeapSys k) (p : PhaseChanged k m t) (cur : k.current=some t) : HeapSys m := by
  obtain ⟨mem,ready,proc⟩ := phaseSame p cur
  exact mem.heapSys sys (ready sys.ready) proc

theorem callback {a mid rs} (p : Seek.Post a mid rs) : OffsetFrame a.caller.mem mid.store := by
  obtain ⟨_,space,_,before,t,args,enter,cur,_,_,_,_,_,_,_,leave⟩ := p
  let d := a.desc.afterPhase enter cur
  have sys := fun h => sysPhase h enter cur
  have active := (Seek.resultingMemory d args.arg3).1
  have files : (Seek.resulting d args.arg3).fileSystem=before.external.fileSystem := by
    unfold Seek.resulting; split <;> rfl
  have enterFS := congrArg KernelData.fileSystem enter.eq_tasks
  have leaveFS := congrArg KernelData.fileSystem leave.eq_tasks
  refine ⟨leave.current.trans (active.trans enter.current),
    leaveFS.trans (files.trans enterFS),
    congrArg (fun sp : Option AddressSpace => sp.getD {}) space,?_⟩
  intro s
  have out : HeapSys (Seek.resulting d args.arg3) := by
    unfold Seek.resulting
    split
    · exact sys s
    · let next := before.external.setOpenFileOffset d.file.entry.openFileId d.file.openFile d.size
      have same : SameMem before.external next := ⟨rfl,rfl,rfl⟩
      have live := sys s
      exact same.heapSys live ⟨live.ready.quiet,noKvm_setOpenFileOffset live.ready.kvm _ _ _
        (fun obj => by rw [d.file.targetIsFile]; intro eq; cases eq),live.ready.noHandler⟩ rfl
  exact sysPhase out leave (active.trans (enter.current.trans cur))

theorem seek {a o rs} (p : Fseek.Public.Post a o rs) : OffsetFrame a.caller.mem o.store := by
  obtain ⟨_,_,core,tail,body⟩ := p
  obtain ⟨_,_,v,inner,_,mid,child,post,end_⟩ := body
  have outer : OffsetFrame a.caller.mem core.mem := by rw [tail.memory]; exact kept (Fflush.pushFrame a.caller)
  have call := kept (Fseek.linkedFrame core)
  have cb := callback post
  change OffsetFrame inner.mem mid.store at cb
  rw [child.memory] at cb
  have final_ := kept ((KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
    (KeptBytes.store _ (Fseek.fp core+8) (0 : BitVec 128)))
  rw [end_]; exact outer.trans (call.trans (cb.trans final_))

theorem tell {a o rs} (p : Ftell.Public.Post a o rs) : OffsetFrame a.caller.mem o.store := by
  obtain ⟨_,_,core,tail,_,_,_,v,inner,_,mid,child,post,end_⟩ := p
  have outer : OffsetFrame a.caller.mem core.mem := by rw [tail.memory]; exact kept (Fflush.pushFrame a.caller)
  have call := kept (Ftell.linkedFrame core)
  have cb := callback post
  change OffsetFrame inner.mem mid.store at cb
  rw [child.memory] at cb
  rw [end_]; exact outer.trans (call.trans cb)

end OffsetFrame
end ProvableZdr.Llama2c.ReadCheckpoint
