import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Resident

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open Sub.KfFields.SpaceValid LinuxUser.Syscalls.Memory

/-- Only a PTE just installed for the checkpoint may still need a physical page. -/
private def Ready (sp : AddressSpace) : Prop :=
  ∀ (v : Nat) d, sp.pages[v]? = some d → d.backing.isSome = true ∨
    ∃ m p, sp.mapping? v = some m ∧ m.kind.filePage? = some p ∧ d.fileState = .file

private theorem blankReady {sp} (h : LayoutFacts sp) (start : Nat) (r : AddressSpace.Region)
    (file : ∃ p, r.kind.filePage? = some p) : Ready (sp.mapRegion start r (fun _ => {backing := none})) := by
  intro v d found
  change (sp.mapRegion start r _).pages.get? v = some d at found
  rw [LinuxUserProofs.Memory.Regions.mapRegion_page] at found
  split at found
  · rename_i inside
    cases found
    obtain ⟨p,k⟩ := file
    right
    refine ⟨r.mapping (v-start) {backing := none},{p with index := p.index + (v-start)},?_,?_,rfl⟩
    · rw [← LinuxUserProofs.Memory.Regions.get?_mappings,
        LinuxUserProofs.Memory.Regions.mapRegion_mapping _ _ _ _ _ h.good.ordered.1 h.good.ordered.2,if_pos inside]
    · change (r.kind.advance (v-start)).filePage? = some ({p with index := p.index + (v-start)})
      cases kind : r.kind <;> simp_all [AddressSpace.BackingKind.advance,AddressSpace.BackingKind.filePage?]
  · exact .inl (h.resident v d found)

private abbrev update := privconst% LinuxUserProofs.Process.SyncFilePair LinuxUserProofs.EngineProjection.updated

private theorem noFileUpdate {data : AddressSpace.Page} {kind : Option AddressSpace.BackingKind} (file size table)
    (absent : kind.bind AddressSpace.BackingKind.filePage? = none) :
    update file size table kind data = data := by
  cases kind with
  | none => rfl
  | some kd => cases kd <;> first | rfl | contradiction

private theorem residentSync {k : KernelData} {id sp table}
    (row : k.space? id = some sp) (prior : RegionBounds sp) (ready : Ready sp)
    (contents : k.fileSystem.contents.get? soloPorts.model = some (.known Llama2c.ckptLen table))
    (dense : ∀ i < BackingStore.pageCount Llama2c.ckptLen, (table.get? i).isSome = true) :
    ∃ out, (k.syncFile soloPorts.model).space? id = some out ∧ RegionBounds out ∧ Resident out := by
  have copies : CopyBacked sp := by
    intro v d f copy
    rcases ready v d f with present | ⟨_,_,_,_,shown⟩
    · exact present
    · cases copy.symm.trans shown
  obtain ⟨sp',atSp',bounds,backed⟩ := syncCheckpoint row prior copies contents dense
  obtain ⟨out,atOut,regs,_,_,_,pages⟩ := (privconst% LinuxUserProofs.Process.SyncFilePair
    LinuxUserProofs.EngineProjection.sync_image) row contents dense
  have eqSpace : sp' = out := Option.some.inj (atSp'.symm.trans atOut)
  subst sp'
  refine ⟨out,atOut,bounds,?_⟩
  intro v d f
  obtain ⟨old,atOld,updated⟩ := Option.map_eq_some_iff.mp ((pages v).symm.trans f)
  cases file : ((sp.mapping? v).map AddressSpace.Mapping.kind).bind AddressSpace.BackingKind.filePage? with
  | none =>
    have eq := noFileUpdate (data := old) soloPorts.model Llama2c.ckptLen table file
    change update _ _ _ _ old = d at updated
    rw [←updated,eq]
    rcases ready v old atOld with resident | ⟨m,p,hit,kind,_⟩
    · exact resident
    · simp [hit,kind] at file
  | some p =>
    obtain ⟨m,atM,kind⟩ := Option.bind_eq_some_iff.mp (by simpa only [Option.bind_map,Function.comp_def] using file :
      (sp.mapping? v).bind (fun m => m.kind.filePage?) = some p)
    unfold AddressSpace.mapping? at atM
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Std.TreeMap.get?_eq_getElem?,
      atOld,Option.some.injEq,exists_eq_left'] at atM
    obtain ⟨⟨start,r⟩,atRegion,rfl⟩ := atM
    have hit : out.mapping? v = some (r.mapping (v-start) d) := by
      have after : out.region? v = some (start,r) := by simpa only [AddressSpace.region?,regs] using atRegion
      simp [AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?,f,after]
    have no := backed v _ hit
    change (d.backing.isNone && (r.kind.advance (v-start)).filePage?.isSome) = false at no
    change (r.kind.advance (v-start)).filePage? = some p at kind
    simpa [kind] using no

/-- The complete checkpoint map preserves the layout invariant in every space.
Synchronization may refresh established checkpoint mappings in peer spaces too. -/
theorem kernelInstall {k : KernelData} (prior : KernelLayout k) (id : AddressSpaceId) {table}
    (contents : k.fileSystem.contents.get? soloPorts.model = some (.known Llama2c.ckptLen table))
    (dense : ∀ i < BackingStore.pageCount Llama2c.ckptLen, (table.get? i).isSome = true)
    {args : Mmap.Arguments} (len : args.length = BitVec.ofNat 64 Llama2c.ckptLen)
    (offset : args.offset = 0) (address : Nat) (mayWrite : Bool) :
    KernelLayout (Mmap.mapFilePages k id args soloPorts.model address mayWrite ⟨0,Nat.zero_le _⟩) := by
  constructor
  · simp only [Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,ite_true]
    rw [(BssStep.syncFile_meta ..).2.2.2.2.1]; exact prior.1
  let start := address / BackingStore.pageSize
  let reg : AddressSpace.Region := {
    pageCount := Range.pageCount args.length
    permissions := args.permissions
    kind := Mmap.fileKind args mayWrite ⟨soloPorts.model,args.offset.toNat / BackingStore.pageSize⟩ }
  let blank (sp : AddressSpace) := sp.mapRegion start reg (fun _ => {backing := none})
  let prepared := k.modifySpace id blank
  have count : Range.pageCount args.length = BackingStore.pageCount Llama2c.ckptLen := by rw [len]; decide
  have kind : reg.kind.filePage? = some ⟨soloPorts.model,0⟩ := by
    dsimp only [reg,Mmap.fileKind]; rw [offset]; split <;> rfl
  have bound : RegionBound reg := by
    intro p hit
    cases Option.some.inj (kind.symm.trans hit)
    exact ⟨rfl,rfl,by simp [reg,count]⟩
  have init (j sp) (atSpace : prepared.space? j = some sp) : Good sp ∧ RegionBounds sp ∧ Ready sp := by
    change (k.modifySpace id blank).space? j = some sp at atSpace
    rw [SpacesValid.space?_modifySpace] at atSpace
    split at atSpace
    · obtain ⟨a,atA,rfl⟩ := Option.map_eq_some_iff.mp atSpace
      have old := prior.2 j a atA
      exact ⟨old.good.mapRegion _ _ _ (fun _ _ _ => rfl),old.bounds.mapRegion _ _ _ bound,
        blankReady old start reg ⟨_,kind⟩⟩
    · have old := prior.2 j sp atSpace
      exact ⟨old.good,old.bounds,fun v p hit => .inl (old.resident v p hit)⟩
  have valid : SpacesValid prepared := fun j sp h => (init j sp h).1
  have before : prepared.fileSystem.contents.get? soloPorts.model = some (.known Llama2c.ckptLen table) := contents
  intro j out found
  simp only [Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,ite_true] at found
  change (prepared.syncFile soloPorts.model).space? j = some out at found
  have original : ∃ sp, prepared.space? j = some sp := by
    have eq := (privconst% LinuxUserProofs.Process.SyncFilePair LinuxUserProofs.EngineProjection.sync_dense) before dense
    rw [eq] at found
    split at found
    · exact ⟨_,found⟩
    · change (prepared.spaces.map _)[j]? = some out at found
      rw [Std.TreeMap.getElem?_map] at found
      obtain ⟨a,atA,_⟩ := Option.map_eq_some_iff.mp found
      exact ⟨a,atA⟩
  obtain ⟨a,atA⟩ := original
  obtain ⟨_,bounds,ready⟩ := init j a atA
  obtain ⟨out',atOut,limits,back⟩ := residentSync atA bounds ready before dense
  obtain rfl := Option.some.inj (atOut.symm.trans found)
  exact ⟨valid.syncFile _ j _ found,limits,back⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
