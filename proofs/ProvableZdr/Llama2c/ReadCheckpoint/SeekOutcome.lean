import ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Inv
import ProvableZdr.Llama2c.ReadCheckpoint.OffsetFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng


/-- The saved return slot belongs to the stack, so adding it after clearing
the FILE's write window leaves the other tracked FILE fields intact. -/
theorem seekLinkedFile {c : Call} (entry : Fflush.Entry c) (rep : FileRep c.mem (Fseek.fp c) .checkpoint) :
    FileRep (Fseek.linked c) (Fseek.fp c) .checkpoint := by
  have push := Fflush.pushFrame c
  have before : FileRep (Fflush.pushed c) (Fseek.fp c) .checkpoint := by
    apply rep.ofFieldsWithFlags push.space
    · rw [Fflush.pushedField entry 0 32 (by decide) (by decide)]; exact rep.flags
    · intro off bits hi; exact Fflush.pushedField entry off bits hi.2.2 hi.2.1
  have cleared : FileRep (Fseek.cleared c) (Fseek.fp c) .checkpoint :=
    Fseek.streamCleared before (WriteRequest.fileAccessOfSpace entry.file push.space)
  have stores := (KeptBytes.store (Fflush.pushed c) (Fseek.fp c+32) (0 : BitVec 128)).trans
    (KeptBytes.store _ (Fseek.fp c+56) (0 : BitVec 64))
  have view : Memory.space (Fseek.cleared c)=Memory.space c.mem := stores.space.trans push.space
  have f := WriteRequest.fileAccessOfSpace entry.file view
  have last := KeptBytes.store (Fseek.cleared c) (Fseek.seekSlot c) Fseek.seekPC
  have at_ (off bits : Nat) (hi : off+bits/8≤Musl.Stdio.fileBytes) (lo : 0<bits/8) :
      field (Fseek.linked c) (Fseek.fp c) off bits=field (Fseek.cleared c) (Fseek.fp c) off bits :=
    last.load (f.readAt off _ hi lo).1 (fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact (f.apartFrame (Apart.of_space' view (entry.apart 4)) off _ hi lo).symm)
  apply cleared.ofFieldsWithFlags last.space
  · change field (Fseek.linked c) (Fseek.fp c) 0 32 &&& ~~~48=FileKind.checkpoint.baseFlags
    rw [at_ 0 32 (by decide) (by decide)]; exact cleared.flags
  · intro off bits hi; exact at_ off bits hi.2.2 hi.2.1

/-- The concrete SEEK_END returns a checkpoint FILE with both read cursors zero. -/
theorem seekEndFile {a o rs} (p : Fseek.Public.Post a o rs) (ready : Fseek.Public.Ready a) :
    FileRep o.store (Fseek.fp a.caller) .checkpoint ∧ field o.store (Fseek.fp a.caller) 8 64=0 ∧
    field o.store (Fseek.fp a.caller) 16 64=0 ∧ Memory.space o.store=Memory.space a.caller.mem ∧ NoArmedTimer o.store := by
  obtain ⟨_,_,core,tail,body⟩ := p
  have h := ready.core tail
  obtain ⟨_,_,v,inner,eq,mid,child,post,end_⟩ := body
  have sp := post.2.1
  have bk := post.2.2.1
  change mid.store.currentSpace?=inner.mem.currentSpace? at sp
  change mid.store.backing=inner.mem.backing at bk
  rw [child.memory] at sp bk
  have view := congrArg (fun sp : Option AddressSpace => sp.getD {}) sp
  have stream := (seekLinkedFile h.entry h.rep).ofFields view (fun off bits _ => Musl.memLoad_of_memory sp bk _ _)
  have f := WriteRequest.fileAccessOfSpace h.entry.file (view.trans (Fseek.linkedFrame core).space)
  have postFile := Fseek.streamFinal stream f
  have ⟨pos,last⟩ := Fseek.finalReadWindow f
  have view₀ : Memory.space core.mem=Memory.space a.caller.mem := tail.memory ▸ (Fflush.pushFrame a.caller).space
  have space := (Fseek.afterSeek h child post).2.2.2.trans view₀
  have timer := Fseek.noTimerAfter h child post
  rw [end_,← show Fseek.fp core=Fseek.fp a.caller from tail.file]
  refine ⟨postFile,pos,last,space,?_⟩
  have fr : KeptBytes mid.store (Fseek.final core mid.store) _ :=
    (KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
      (KeptBytes.store _ (Fseek.fp core+8) (0 : BitVec 128))
  obtain ⟨_,store⟩ := fr.eq
  change NoArmedTimer (Fseek.final core mid.store)
  rw [store]; exact timer

theorem seekDescriptionKept {k m writes} (d : Seek.Description k) (fr : KeptBytes k m writes) :
    ∃ e : Seek.Description m, e.file.file=d.file.file ∧ e.file.openFile.offset=d.file.openFile.offset ∧ e.size=d.size := by
  obtain ⟨b,rfl⟩ := fr.eq
  exact ⟨{d with file:={d.file with}},rfl,rfl,rfl⟩

def descEnd {k} (d : Seek.Description k) : Seek.Description (Seek.resulting d 2) :=
  { d with
    file:={d.file with
      openFile:={d.file.openFile with offset:=d.size}
      openFilePresent:=by
        change ((k.setOpenFileOffset d.file.entry.openFileId d.file.openFile d.size).openFiles.openFiles.get? _)=_
        simp [KernelData.setOpenFileOffset,OpenFileTable.insert] }
    offsetBound:=d.sizeBound }

private theorem endDescription {a mid rs} (post : Seek.Post a mid rs) (mode : (word a.caller.args 2).setWidth 32=2) :
    ∃ d : Seek.Description mid.store, d.file.file=a.desc.file.file ∧ d.file.openFile.offset=a.desc.size ∧ d.size=a.desc.size := by
  obtain ⟨_,_,_,before,tid,args,phase,cur,_,_,_,_,wh,_,_,back⟩ := post
  rw [mode] at wh; change args.arg3=2 at wh
  let selected := a.desc.afterPhase phase cur
  change PhaseChanged (Seek.resulting selected args.arg3) mid.store tid at back
  rw [wh] at back
  have active := (Seek.resultingMemory selected 2).1.trans (phase.current.trans cur)
  exact ⟨(descEnd selected).afterPhase back active,rfl,rfl,rfl⟩

/-- The real SEEK_END moves fd 3 to the byte length. Reconstruct the
description selected in the task which returned, including terminal FILE stores. -/
theorem seekEndDescription {a o rs} (post : Fseek.Public.Post a o rs) (ready : Fseek.Public.Ready a) :
    ∃ d : Seek.Description o.store, d.file.file=a.desc.file.file ∧ d.file.openFile.offset=a.desc.size ∧ d.size=a.desc.size := by
  obtain ⟨_,_,inner,tail,core⟩ := post
  have h := ready.core tail
  obtain ⟨_,_,v,child,eq,mid,called,callback,store⟩ := core
  have mode := called.mode.trans h.whence
  obtain ⟨d,inode,offset,len⟩ := endDescription callback mode
  rw [store]
  have fr : KeptBytes mid.store (Fseek.final inner mid.store) _ :=
    (KeptBytes.store mid.store (Fseek.fp inner) (memLoad mid.store (Fseek.fp inner) 32 &&& 4294967279)).trans
      (KeptBytes.store _ (Fseek.fp inner+8) (0 : BitVec 128))
  obtain ⟨e,id,pos,size⟩ := seekDescriptionKept d fr
  have transported {k m : KernelData} (e : m=k) (desc : Seek.Description k) :
      (Ftell.transport e desc).file.file=desc.file.file ∧ (Ftell.transport e desc).size=desc.size := by
    cases e; exact ⟨rfl,rfl⟩
  have kept := transported eq a.desc
  exact ⟨e,id.trans (inode.trans kept.1),pos.trans (offset.trans kept.2),size.trans (len.trans kept.2)⟩

/-- All heap kernel preconditions still hold following the offset update and
both scheduler transitions, before and after the final FILE stores. -/
theorem seekEndSys {a o rs} (p : Fseek.Public.Post a o rs) (sys : HeapSys a.snapshot) : HeapSys o.store := by
  obtain ⟨_,_,core,tail,body⟩ := p
  obtain ⟨_,_,v,inner,eq,mid,child,post,end_⟩ := body
  have s := (OffsetFrame.callback post).sys (show HeapSys inner.mem from eq ▸ sys)
  have stores := (KeptBytes.store mid.store (Fseek.fp core) (memLoad mid.store (Fseek.fp core) 32 &&& 4294967279)).trans
    (KeptBytes.store _ (Fseek.fp core+8) (0 : BitVec 128))
  rw [end_]; exact s.of_kept stores

end ProvableZdr.Llama2c.ReadCheckpoint
