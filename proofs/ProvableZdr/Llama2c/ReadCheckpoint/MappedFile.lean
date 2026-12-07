import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MmapFile
import ProvableZdr.Llama2c.ReadCheckpoint.ReopenDescriptor
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Mallocng Musl.Mman Mmap.MmapFile Mmap

private theorem filePageMember {k : KernelData} {file len pages i page}
    (contents : k.fileSystem.contents.get? file = some (.known len pages))
    (hit : pages.get? i = some page) : page ∈ k.fileSystem.pages := by
  apply List.mem_flatMap.mpr
  refine ⟨(file,.known len pages),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr contents,?_⟩
  exact List.mem_map.mpr ⟨(_,page),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩

/-- Every cell of a newly installed checkpoint page comes from the inode. Other
    locations retain their previous physical page, including on a failed mmap. -/
private theorem chosenLocation {k : KernelData} {t : Task} {sp : AddressSpace}
    (d : Source k) (cur : k.currentTask? = some t) (sel : k.space? t.space = some sp)
    (valid : Basic.Space.RegionsOk sp)
    (fresh : ∀ x mp pg, sp.mappingAt? x = some mp → mp.kind.filePage? = some pg → pg.file ≠ d.file.file)
    (choice : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false)) {x page off}
    (loc : Memory.location (Memory.space (chosenEffect k t.space d.file.file choice).kernel) x = some (page,off)) :
    Memory.location (Memory.space k) x = some (page,off) ∨ page ∈ k.fileSystem.pages := by
  cases choice with
  | failed _ => exact .inl loc
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
  | allocated a =>
    have h := Basic.Space.mmapFileRO_frame_and_permissions cur sel valid d.contents d.dense a.val lengthWord 3
      (fun x _ mp pg hm hp => fresh x mp pg hm hp)
    by_cases outside : Basic.Space.Outside (a.val / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount lengthWord) x
    · exact .inl ((h.1.location outside).symm.trans loc)
    · right
      let out := (Mmap.installFile k t.space fileArgs d.file.file a.val false ⟨0,Nat.zero_le _⟩).kernel
      change Memory.location (Memory.space out) x = _ at loc
      cases hm : (Memory.space out).mappingAt? x with
      | none => simp [Memory.location,AddressSpace.resolve,hm] at loc
      | some mp =>
        cases hb : mp.backing with
        | none => simp [Memory.location,AddressSpace.resolve,hm,hb] at loc
        | some p =>
          have eq := (Memory.location_of_mapping _ _ _ _ hm hb).symm.trans loc
          cases (congrArg Prod.fst (Option.some.inj eq) : p=page)
          exact filePageMember d.contents ((h.2 x outside).2 mp page hm hb)

theorem keptFileViews {a b : KernelData} {tid writes}
    (h : Musl.CallsKeptApart a b tid id writes) :
    b.currentSpace? = a.currentSpace? ∧ b.fileSystem = a.fileSystem := by
  obtain ⟨⟨task,phase,k,found,times,store⟩,_⟩ := h
  have fs {x y : KernelData} (hist : TimersExpired x y) : y.fileSystem = x.fileSystem := by
    induction hist with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih
  rw [store]
  exact ⟨times.memory.1.trans (currentSpace_setTask_of_found _ tid task _ found rfl), (fs times).trans rfl⟩

/-- Across the actual wrapper and the kernel's file mapping, both allocation
    invariants and every input inode byte survive. -/
theorem mmapFileTimerMemory {a : Activation} {o rs} (ready : ReadyWith a True) (post : timerFileSpec.post a o rs)
    (allocated : Basic.Space.Allocated a.caller.mem) (apart : Basic.Space.FilesApart a.caller.mem) :
    Basic.Space.Allocated o.store ∧ Basic.Space.FilesApart o.store ∧
    ∀ {file pages bytes}, FileImage a.caller.mem file pages bytes → FileImage o.store file pages bytes := by
  let m := a.caller.mem
  obtain ⟨t,s,_,_,_,_,_,before,_,effect,_,_,_,after_,frame⟩ := post
  obtain ⟨sel,tree⟩ := keptFileViews before
  have view : Memory.space s.external = Memory.space m := before.space fun _ => rfl
  obtain ⟨u,sp,atTask,chosen,src,choice,which,rfl,rfl⟩ := effect
  let dst := (chosenEffect s.external u.space src.file.file choice).kernel
  have fields := chosen_fields src u.space choice
  have viewOut : Memory.space o.store = Memory.space dst := after_.space fun _ => rfl
  have fs : o.store.fileSystem = s.external.fileSystem :=
    (keptFileViews after_).2.trans fields.2.2.2.2.2.2.1
  have currentSp : s.external.space? u.space = some sp := by
    simpa only [KernelData.currentSpace?,atTask,Option.bind_some] using chosen
  have original : Memory.space m=sp := by rw [←view]; simp only [Memory.space,chosen,Option.getD_some]
  have valid := ready.valid sp (sel ▸ chosen)
  have fresh : ∀ x mp pg, sp.mappingAt? x = some mp → mp.kind.filePage? = some pg → pg.file ≠ src.file.file :=
    fun x mp pg hm hp => which ▸ ready.fresh x mp pg (original ▸ hm) hp
  refine ⟨⟨fun p hp => frame.nextPage ▸ allocated.files p (fs.trans tree ▸ hp),?_⟩,?_,?_⟩
  · intro x p off loc
    rw [frame.nextPage]
    rcases chosenLocation src atTask currentSp valid fresh choice (viewOut ▸ loc) with old | file
    · exact allocated.mapped x p off (view ▸ old)
    · exact allocated.files p (tree ▸ file)
  · have was : Basic.Space.FilesApart s.external := fun x mp pg hm hw hb => tree ▸ apart x mp pg (view ▸ hm) hw hb
    have kept : Basic.Space.FilesApart dst := by
      cases choice with
      | failed _ => exact was
      | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
      | allocated addr =>
        exact Basic.Space.mmapFileRO_filesApart atTask currentSp valid src.contents src.dense
          addr.val lengthWord 3 (fun x _ mp pg hm hp => fresh x mp pg hm hp) was
    intro x mp pg hm hw hb member
    exact kept x mp pg (viewOut ▸ hm) hw hb (fields.2.2.2.2.2.2.1 ▸ fs ▸ member)
  · intro file pages bytes img
    apply img.preserve (fs.trans tree)
    intro pg member off bound
    apply frame.cells pg off bound
    intro w hw j hj loc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact writable_noFile apart ready.entry.frame.1 hj loc member
    · exact writable_noFile apart ready.entry.errno hj loc member

theorem mmapFileMemory {a : Activation} {o rs} (ready : FileReady a) (post : fileSpec.post a o rs)
    (allocated : Basic.Space.Allocated a.caller.mem) (apart : Basic.Space.FilesApart a.caller.mem) :
    Basic.Space.Allocated o.store ∧ Basic.Space.FilesApart o.store ∧
    ∀ {file pages bytes}, FileImage a.caller.mem file pages bytes → FileImage o.store file pages bytes :=
  mmapFileTimerMemory {ready with noTimer := True.intro} post allocated apart

end ProvableZdr.Llama2c.ReadCheckpoint
