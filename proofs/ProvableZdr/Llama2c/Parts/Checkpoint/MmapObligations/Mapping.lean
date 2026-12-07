import ProvableZdr.Llama2c.ReadCheckpoint.MappedFile
import ProvableZdr.Llama2c.ReadCheckpoint.Mmap.MapMemory
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Updates
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWalkStep

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReaderMmap
open LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open X86Proofs Composition Composition.Concrete Basic ReadCheckpoint.Mmap Llama2c.ReadCheckpoint Calls.AllocatorReplies
open LinuxUserProofs.Memory.Regions
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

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
    (valid : Space.RegionsOk sp)
    (fresh : ∀ x mp pg, sp.mappingAt? x = some mp → mp.kind.filePage? = some pg → pg.file ≠ d.file.file)
    (choice : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false)) {x page off}
    (loc : Memory.location (Memory.space (chosenEffect k t.space d.file.file choice).kernel) x = some (page,off)) :
    Memory.location (Memory.space k) x = some (page,off) ∨ page ∈ k.fileSystem.pages := by
  cases choice with
  | failed _ => exact .inl loc
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
  | allocated a =>
    have h := Space.mmapFileRO_frame_and_permissions cur sel valid d.contents d.dense a.val lengthWord 3
      (fun x _ mp pg hm hp => fresh x mp pg hm hp)
    by_cases outside : Space.Outside (a.val / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount lengthWord) x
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

private theorem chosenLow {k : KernelData} (d : Source k) {t : Task} {sp : AddressSpace}
    (cur : k.currentTask?=some t) (found : k.space? t.space=some sp) (valid : Space.RegionsOk sp)
    (fresh : ∀ x mp pg, sp.mappingAt? x=some mp → mp.kind.filePage?=some pg → pg.file≠d.file.file)
    {m : Nat} (choice : LinuxUser.Syscalls.Memory.Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) (low : LaunchState.LowPages sp) :
    LaunchState.LowPages (Memory.space (chosenEffect k t.space d.file.file choice).kernel) := by
  have mine : Memory.space k=sp := by
    simp only [Memory.space,KernelData.currentSpace?,cur,Option.bind_some,found,Option.getD_some]
  cases choice with
  | failed e => exact mine ▸ low
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces≠true) h).elim
  | allocated a =>
    obtain ⟨place,eq⟩ := placementOfCandidate a.property
    have frame := Space.mmapFileRO cur found valid d.contents d.dense a.val lengthWord 3
      (fun x _ m pg hm hp => fresh x m pg hm hp)
    have text : sp.mappingAt? 0x400000≠none := by
      simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using low.header
    have above := place.aboveText text
    have aligned := place.aligned
    rw [eq] at above aligned
    have same (page : Nat) (lo : page≤0x400) :
        (Memory.space (chosenEffect k t.space d.file.file (.allocated a)).kernel).mapping? page=sp.mapping? page := by
      have out : Space.Outside (a.val/BackingStore.pageSize) (Syscalls.Memory.Range.pageCount lengthWord) (page*4096) :=
        .inl (by unfold BackingStore.pageSize; omega)
      have e : (Memory.space (chosenEffect k t.space d.file.file (.allocated a)).kernel).mappingAt? (page*4096)=
          (Memory.space k).mappingAt? (page*4096) := frame.mappings _ out
      rw [mine] at e
      simpa [AddressSpace.mappingAt?,BackingStore.pageSize] using e
    exact ⟨fun nil => low.header ((same _ (by decide)).symm.trans nil),
      fun page lo mp hit => low.nonStack page lo mp ((same _ lo).symm.trans hit)⟩

private theorem syncRegions {k : KernelData} {file sz pages} {id : AddressSpaceId} {s : AddressSpace}
    (known : k.fileSystem.contents.get? file = some (.known sz pages))
    (dense : ∀ i < BackingStore.pageCount sz, (pages.get? i).isSome = true)
    (sel : k.space? id = some s) :
    ∃ out, (k.syncFile file).space? id = some out ∧ out.regions = s.regions ∧ out.programBreak = s.programBreak := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨s,sel,rfl,rfl⟩
  · rw [noHoles known dense,known]
    change ∃ out : AddressSpace, (k.spaces.map _)[id]? = some out ∧ out.regions = s.regions ∧ out.programBreak = s.programBreak
    rw [Std.TreeMap.getElem?_map,show k.spaces[id]?=some s from sel]
    exact ⟨_,rfl,rfl,rfl⟩


private theorem installedFiles {k : KernelData} {t : Task} {sp : AddressSpace}
    (d : Source k) (cur : k.currentTask? = some t) (sel : k.space? t.space = some sp)
    (ok : Space.RegionsOk sp) (files : RegionFiles d.file.file sp) (addr : Nat) :
    RegionFiles d.file.file (Memory.space
      (Mmap.installFile k t.space fileArgs d.file.file addr false ⟨0,Nat.zero_le _⟩).kernel) := by
  let first := addr / BackingStore.pageSize
  let reg : AddressSpace.Region := {
    pageCount := Syscalls.Memory.Range.pageCount lengthWord
    permissions := fileArgs.permissions
    kind := Mmap.fileKind fileArgs false ⟨d.file.file,0⟩ }
  let add := fun (s : AddressSpace) => s.mapRegion first reg (fun _ => {backing := none})
  let mapped := k.modifySpace t.space add
  let dst := (Mmap.installFile k t.space fileArgs d.file.file addr false ⟨0,Nat.zero_le _⟩).kernel
  have out : dst = mapped.syncFile d.file.file := by
    simp only [dst,Mmap.installFile,Mmap.mapFilePages,Syscalls.Effect.returning,
      Nat.zero_mul,KernelData.copyFilePages,↓reduceIte]
    rfl
  have selected : mapped.space? t.space = some (add sp) := by
    change (k.spaces.modify t.space add)[t.space]? = some _
    rw [Std.TreeMap.getElem?_modify_self,show k.spaces[t.space]?=some sp from sel]
    rfl
  obtain ⟨sp', hit, table, _⟩ := syncRegions (k := mapped) d.contents d.dense selected
  have task : dst.currentTask? = some t := by
    rw [out]
    have back := syncOnlySpaces (k := mapped) d.contents d.dense
    exact (congrArg KernelData.currentTask? back).trans cur
  have view : Memory.space dst = sp' := by
    rw [Memory.space,KernelData.currentSpace?,task,Option.bind_some,out,hit,Option.getD_some]
  change RegionFiles _ (Memory.space dst)
  rw [view]
  intro key r hr
  rw [table] at hr
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hr
  change (key,r) ∈ ((sp.unmapPages first reg.pageCount).regions.insert first reg).toList at mem
  rcases (insert_regions_member _ _ _ _).mp mem with eqn | ⟨_,old⟩
  · cases eqn
    intro pg h
    change some _ = some pg at h
    cases h
    exact ⟨rfl,rfl,rfl,rfl⟩
  · exact files.unmap ok _ _ _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp old)

/-- A failed choice leaves the space intact. A successful choice adds private,
    read-only checkpoint pages while retaining the old executable mappings. -/
theorem chosenUpdate {k : KernelData} {t : Task} {sp : AddressSpace}
    (d : Source k) (cur : k.currentTask? = some t) (sel : k.space? t.space = some sp)
    (fresh : ∀ x mp pg, sp.mappingAt? x = some mp → mp.kind.filePage? = some pg → pg.file ≠ d.file.file)
    (ch : Mmap.Choice sp k.placementFloor fileArgs (.ofFile fileArgs false))
    (facts : SpaceFacts d.file.file k) (apart : Space.FilesApart k) (low : LaunchState.LowPages (Memory.space k)) :
    let dst := (chosenEffect k t.space d.file.file ch).kernel
    Update d.file.file k dst ∧ Space.FilesApart dst ∧ LaunchState.LowPages (Memory.space dst) ∧
      ∃ sp', dst.space? t.space = some sp' := by
  have view : Memory.space k = sp := by simp [Memory.space,KernelData.currentSpace?,cur,sel]
  have ok := view ▸ facts.ordered
  refine ⟨?_,?_,chosenLow d cur sel ok fresh ch (view ▸ low),?_⟩
  · cases ch with
    | failed _ => exact Update.refl facts
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated a =>
      let dst := (chosenEffect k t.space d.file.file (.allocated a)).kernel
      have keep := chosen_fields d t.space (.allocated a)
      have backing : dst.backing = k.backing := keep.2.2.2.2.2.1
      have tree : dst.fileSystem = k.fileSystem := keep.2.2.2.2.2.2.1
      have mapped := Space.mmapFileRO_frame_and_permissions cur sel ok d.contents d.dense a.val lengthWord 3
        (fun x _ mp pg hm hp => fresh x mp pg hm hp)
      refine ⟨⟨installedFiles d cur sel ok (view ▸ facts.regions) a.val, ?_,
        ⟨fun p hp => backing ▸ facts.allocated.files p (tree ▸ hp), ?_⟩,
        tree, fun p _ i _ => congrArg (fun b : BackingStore => b.read p i) backing⟩,?_⟩
      · intro x mp hit exec
        by_cases outside : Space.Outside (a.val / BackingStore.pageSize) (Syscalls.Memory.Range.pageCount lengthWord) x
        · exact ⟨mp,(mapped.1.mappings x outside).symm.trans hit,exec⟩
        · have perm := (mapped.2 x outside).1
          change ((Memory.space dst).mappingAt? x).map (·.permissions) = some fileArgs.permissions at perm
          change (Memory.space dst).mappingAt? x = some mp at hit
          rw [hit] at perm
          have denied : mp.permissions.execute = false :=
            congrArg AddressSpace.Permissions.execute (Option.some.inj perm)
          rw [denied] at exec
          contradiction
      · intro x p off loc
        rw [show (chosenEffect k t.space d.file.file (.allocated a)).kernel.backing = _ from backing]
        rcases chosenLocation d cur sel ok fresh (.allocated a) loc with old | file
        · exact facts.allocated.mapped _ _ _ old
        · exact facts.allocated.files _ file
      · obtain ⟨sp',hit,next,_,_⟩ := installedRegions (BitVec.ofNat 64 a.val) 3 sel d.contents d.dense
        unfold installed at hit
        rw [(placementOfCandidate a.property).2] at hit
        have task := (chosen_currentTask d t.space (.allocated a)).trans cur
        change dst.currentTask? = some t at task
        change dst.space? t.space = some sp' at hit
        change Space.RegionsOk (Memory.space dst)
        rw [Memory.space,KernelData.currentSpace?,task,Option.bind_some,hit,Option.getD_some]
        exact next ok
  · cases ch with
    | failed _ => exact apart
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated a =>
      exact Space.mmapFileRO_filesApart cur sel ok d.contents d.dense a.val lengthWord 3
        (fun x _ mp pg hm hp => fresh x mp pg hm hp) apart
  · cases ch with
    | failed _ => exact ⟨sp,sel⟩
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated a =>
      obtain ⟨sp',hit⟩ := installedSpace (BitVec.ofNat 64 a.val) 3 sel d.contents d.dense
      unfold installed at hit
      rw [(placementOfCandidate a.property).2] at hit
      exact ⟨sp',hit⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ReaderMmap
