import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekHeap

namespace ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

set_option maxRecDepth 12000 in
/-- The SEEK_END clears the two read pointers while preserving both FILE list
    links. The equalities hold at the actual return after any timer deliveries. -/
theorem seekFields {a o rs} (ready : Fseek.Public.Timer.Ready a) (post : Fseek.Public.Timer.Post a o rs) :
    Fflush.consumed o.store (Fseek.fp a.caller) ∧
    ∀ off ∈ [104,112], field o.store (Fseek.fp a.caller) off 64 = field a.caller.mem (Fseek.fp a.caller) off 64 := by
  obtain ⟨_,_,core,tail,_,_,_,inner,_,mid,child,cb,time⟩ := post
  have h := ready.core tail
  have sp := cb.2.1
  have bk := cb.2.2.1
  change mid.store.currentSpace? = inner.mem.currentSpace? at sp
  change mid.store.backing = inner.mem.backing at bk
  rw [child.memory] at sp bk
  have view := congrArg (fun sp : Option AddressSpace => sp.getD {}) sp
  have access := WriteRequest.fileAccessOfSpace h.entry.file (view.trans (Fseek.linkedFrame core).space)
  have endAt (off : Nat) : field o.store (Fseek.fp core) off 64 = field (Fseek.final core mid.store) (Fseek.fp core) off 64 :=
    Musl.memLoad_of_memory time.memory.1 time.memory.2.1 _ _
  have zero := Fseek.finalReadWindow access
  rw [← show Fseek.fp core = Fseek.fp a.caller from tail.file]
  refine ⟨((endAt 8).trans zero.1).trans ((endAt 16).trans zero.2).symm,?_⟩
  intro off member
  have ch : off = 104 ∨ off = 112 := by simpa using member
  have fits : off+8 ≤ Musl.Stdio.fileBytes := by rcases ch with rfl|rfl <;> decide
  have away : 64 ≤ off := by omega
  let fp := Fseek.fp core
  let finish := (KeptBytes.store mid.store fp (memLoad mid.store fp 32 &&& 4294967279)).trans
    (KeptBytes.store (memStore mid.store fp (memLoad mid.store fp 32 &&& 4294967279)) (fp+8) (0 : BitVec 128))
  have finalField : field (Fseek.final core mid.store) fp off 64 = field mid.store fp off 64 := by
    apply finish.load (access.readAt off 8 fits (by decide)).1
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · simpa [fp] using access.apartAt off 8 0 4 fits (by decide) (by decide) (by decide) (.inr (by omega))
    · obtain rfl := List.mem_singleton.mp hx
      exact access.apartAt off 8 8 16 fits (by decide) (by decide) (by decide) (.inr (by omega))
  apply (endAt off).trans (finalField.trans ((Musl.memLoad_of_memory sp bk _ _).trans ((Fseek.linkedField h.entry off 64 fits (by decide) (.inr away)).trans ?_)))
  change field core.mem (Fseek.fp core) off 64 = field a.caller.mem (Fseek.fp core) off 64
  rw [tail.memory,show Fseek.fp core = Fseek.fp a.caller from tail.file]
  exact Fflush.pushedField ready.entry off 64 fits (by decide)

set_option maxRecDepth 12000 in
/-- ftell's SEEK_CUR leaves every FILE field intact. -/
theorem tellField {a o rs} (ready : Ftell.Public.Timer.Ready a) (post : Ftell.Public.Timer.Post a o rs)
    (off bits : Nat) (fits : off+bits/8 ≤ Musl.Stdio.fileBytes) (nz : 0 < bits/8) :
    field o.store (Ftell.fp a.caller) off bits = field a.caller.mem (Ftell.fp a.caller) off bits := by
  obtain ⟨_,_,core,tail,_,_,_,inner,_,mid,child,cb,time⟩ := post
  have h := (ready.core tail).toEntry
  have f : Ftell.fp core = Ftell.fp a.caller := tail.file
  have sp := cb.2.1
  have bk := cb.2.2.1
  change mid.store.currentSpace? = inner.mem.currentSpace? at sp
  change mid.store.backing = inner.mem.backing at bk
  rw [child.memory] at sp bk
  rw [←f]
  apply (Musl.memLoad_of_memory time.memory.1 time.memory.2.1 _ _).trans ((Musl.memLoad_of_memory sp bk _ _).trans ?_)
  apply Eq.trans _ (show field core.mem (Ftell.fp core) off bits = field a.caller.mem (Ftell.fp core) off bits by
    rw [tail.memory,f]; exact Fflush.pushedField ready.entry off bits fits nz)
  apply (Ftell.linkedFrame core).load (h.file.readAt off _ fits nz).1
  intro x hx
  rcases List.mem_append.mp hx with spill|push
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp spill
    exact (h.file.apartFrame (h.separate a.1) off _ fits nz).symm
  · obtain rfl := List.mem_singleton.mp push
    exact (h.file.apartFrame (h.separate 2) off _ fits nz).symm

private theorem callbackDescription {a m rs} (post : Seek.Timer.Post a m rs)
    (mode : (word a.caller.args 2).setWidth 32 = 1) :
    ∃ d : Seek.Description m.store, d.file.file = a.desc.file.file := by
  obtain ⟨_,_,_,_,tid,args,_,elapsed,in_,cur,_,_,_,_,wh,_,_,resumed,exit_,late⟩ := post
  rw [mode] at wh; change args.arg3 = 1 at wh
  rw [wh] at exit_
  let active := (Seek.Timer.afterExpiry a.desc elapsed).afterPhase in_ cur
  change PhaseChanged _ resumed tid at exit_
  exact ⟨Seek.Timer.afterExpiry (active.afterPhase exit_ (in_.current.trans cur)) late,rfl⟩

/-- The successful teller returns with fd 3 still selecting its model inode. -/
theorem tellDescriptor {a o rs} (post : Ftell.Public.Timer.Post a o rs) :
    DescriptorIs o.store 3 (.file a.desc.file.file) := by
  obtain ⟨_,_,core,_,_,_,_,inner,eq,mid,child,cb,time⟩ := post
  obtain ⟨d,atFile⟩ := callbackDescription cb (by change (word inner.args 2).setWidth 32 = 1; rw [child.mode]; rfl)
  let e := Seek.Timer.afterExpiry d time
  have same {k m : KernelData} (p : m = k) (v : Seek.Description k) : (Ftell.transport p v).file.file = v.file.file := by
    cases p; rfl
  have id : e.file.file = a.desc.file.file := atFile.trans (same eq a.desc)
  exact ⟨e.table,e.file.entry,e.file.openFile,e.selected,e.descriptor ▸ e.file.descriptorPresent,
    e.file.openFilePresent,id ▸ e.file.targetIsFile⟩

end ProvableZdr.Llama2c.ReadCheckpoint.TimerReader
