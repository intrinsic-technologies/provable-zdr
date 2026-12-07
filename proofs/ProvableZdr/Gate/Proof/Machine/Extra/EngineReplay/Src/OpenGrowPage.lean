import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowRetry
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenPath
import LinuxUserProofs.Memory.Regions

/-! # The open path below a stack growth

The open path check reads one eight-byte word from the path (`checkUserString`). When that word
reaches the page below a stack, the stack grows from that page. The path's three bytes sit on
mapped pages below it.

* `growsAbovePath`: a growth for the path word starts above the page of every path byte.
* `growKeepsPath`: a growth that starts above the path keeps the path's bytes. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.OpenGrowPage
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-! ## A growth starts above the path -/

/-- A growth starts at the faulting page. -/
theorem outcome_start {k : KernelData} {id : AddressSpaceId} {lim : ResourceLimits} {x start count : Nat}
    {perms : AddressSpace.Permissions} {kind : AddressSpace.BackingKind}
    (h : StackGrowth.outcome k id lim x = .grows start count perms kind) : start = x / BackingStore.pageSize := by
  unfold StackGrowth.outcome at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl

/-- A readable byte lies on a mapped page. -/
theorem contains_of_readByte {sp : AddressSpace} {b : BackingStore} {acc : AddressSpace.Access} {x : Nat}
    {v : UInt8} (h : sp.readByte? b acc x = some v) : sp.mappings.contains (x / BackingStore.pageSize) = true := by
  rw [Std.TreeMap.contains_eq_isSome_getElem?, ← Std.TreeMap.get?_eq_getElem?,
    LinuxUserProofs.Memory.Regions.get?_mappings]
  cases m : sp.mapping? (x / BackingStore.pageSize) with
  | some _ => rfl
  | none =>
    simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?, m] at h

/-- **A growth for the path word starts above the path.** The word's first fault is past the
three readable path bytes, on a page Linux finds unmapped, so the path's pages lie below it. -/
theorem growsAbovePath {k : KernelData} {id : AddressSpaceId} {a : AddressSpace} {lim : ResourceLimits}
    {p start count : Nat} {perms : AddressSpace.Permissions} {kind : AddressSpace.BackingKind} {name : UInt8}
    (space : k.space? id = some a) (literal : (a.readPrefix k.backing .read p 3).bytes = [47,name,0])
    (grows : StackGrowth.accessOutcome k id lim .read p 8 = .grows start count perms kind) :
    p / BackingStore.pageSize < start ∧ (p+1) / BackingStore.pageSize < start ∧
      (p+1+1) / BackingStore.pageSize < start := by
  obtain ⟨_,b0,t0⟩ := ChildTrack.readPrefix_cons literal
  obtain ⟨_,b1,t1⟩ := ChildTrack.readPrefix_cons t0
  obtain ⟨_,b2,_⟩ := ChildTrack.readPrefix_cons t1
  simp only [StackGrowth.accessOutcome,space] at grows
  split at grows
  · rename_i short
    have atStart := outcome_start grows
    have unmapped := stackGrowth_grows_unmapped space grows
    rw [← atStart] at unmapped
    generalize a.accessiblePrefix k.backing .read p 8 = reached at atStart short
    have away {y : Nat} {v : UInt8} (byte : a.readByte? k.backing .read y = some v) :
        y / BackingStore.pageSize ≠ start := by
      intro eq
      have mapped := contains_of_readByte byte
      rw [eq,unmapped] at mapped
      cases mapped
    have past : 3 ≤ reached := by
      rcases (show reached = 0 ∨ reached = 1 ∨ reached = 2 ∨ 3 ≤ reached by omega) with r | r | r | r
      · subst r; exact absurd atStart.symm (away b0)
      · subst r; exact absurd atStart.symm (away b1)
      · subst r; exact absurd atStart.symm (by simpa only [Nat.add_assoc] using away b2)
      · exact r
    have le {i : Nat} (lt : i < reached) : (p+i) / BackingStore.pageSize ≤ start :=
      atStart ▸ Nat.div_le_div_right (by omega)
    refine ⟨?_,?_,?_⟩
    · exact Nat.lt_of_le_of_ne (le (i := 0) (by omega)) (away b0)
    · exact Nat.lt_of_le_of_ne (le (i := 1) (by omega)) (away b1)
    · exact Nat.lt_of_le_of_ne (by simpa only [Nat.add_assoc] using le (i := 2) (by omega)) (away b2)
  · cases grows

/-! ## A growth keeps the pages below it -/

/-- What a mapping at `start` keeps of a region that starts below it. -/
def leftPiece (start k : Nat) (r : AddressSpace.Region) : AddressSpace.Region :=
  if k + r.pageCount ≤ start then r else r.slice 0 (start - k)

private theorem outside_key {r q : AddressSpace.Region} {k f start count : Nat} (low : k < start)
    (h : (k,q) ∈ r.outside f start count) : f = k ∧ q = leftPiece start k r := by
  have info := mem_outside h
  have same : k = f := by rcases info.2.2.2 with e | e <;> omega
  subst same
  refine ⟨rfl,?_⟩
  unfold AddressSpace.Region.outside at h
  unfold leftPiece
  by_cases apart : k + r.pageCount ≤ start
  · have : (decide (k + r.pageCount ≤ start) || decide (start + count ≤ k)) = true := by simp [apart]
    simp only [this,ite_true,List.mem_singleton,Prod.mk.injEq] at h
    rw [ite_eq_left apart,h.2]
  · have : (decide (k + r.pageCount ≤ start) || decide (start + count ≤ k)) = false := by
      simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]; omega
    simp only [this,Bool.false_eq_true,ite_false,List.mem_append,low,ite_true,List.mem_singleton,
      Prod.mk.injEq] at h
    rw [ite_eq_right apart]
    rcases h with ⟨_,e⟩ | right
    · exact e
    · split at right
      · simp only [List.mem_singleton,Prod.mk.injEq] at right; omega
      · cases right

private theorem left_mem (r : AddressSpace.Region) {k start count : Nat} (low : k < start) :
    (k,leftPiece start k r) ∈ r.outside k start count := by
  unfold AddressSpace.Region.outside leftPiece
  by_cases apart : k + r.pageCount ≤ start
  · have : (decide (k + r.pageCount ≤ start) || decide (start + count ≤ k)) = true := by simp [apart]
    simp [this,apart]
  · have late : ¬ start + count ≤ k := by omega
    simp only [apart,late,decide_false,Bool.or_self,Bool.false_eq_true,ite_false,low,ite_true]
    exact List.mem_append_left _ (List.mem_singleton_self _)

/-- Mapping pages at `start` keeps each region below `start`, cut at `start`. -/
theorem mapPages_regions_below (sp : AddressSpace) (start first count : Nat)
    (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (grows : Bool)
    (nonzero : count ≠ 0) {k : Nat} (low : k < start) :
    (sp.mapPages start first count perms kind grows).regions[k]? = (sp.regions[k]?).map (leftPiece start k) := by
  unfold AddressSpace.mapPages
  rw [mapRegion_regions _ _ _ _ nonzero,Std.TreeMap.getElem?_insert,
    if_neg (by rw [Nat.compare_eq_eq]; omega)]
  cases found : sp.regions[k]? with
  | none =>
    rw [getElem?_foldl_insert_of_not_mem]
    · rfl
    · rintro ⟨x1,x2⟩ member rfl
      obtain ⟨⟨f,r⟩,present,piece⟩ := List.mem_flatMap.mp member
      obtain ⟨rfl,_⟩ := outside_key low piece
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present] at found
      cases found
  | some r =>
    apply getElem?_foldl_insert_of_unique
    · exact List.mem_flatMap.mpr ⟨(k,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,left_mem r low⟩
    · intro w member
      obtain ⟨⟨f,r'⟩,present,piece⟩ := List.mem_flatMap.mp member
      obtain ⟨rfl,rfl⟩ := outside_key low piece
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present] at found
      cases found
      rfl

/-- A stack growth keeps each region below its first page, cut there, and maps its pages. -/
theorem grow_space (k : KernelData) (id : AddressSpaceId) (sp : AddressSpace) (found : k.space? id = some sp)
    (start count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (nonzero : count ≠ 0) :
    ∃ grown, (StackGrowth.grow k id start count perms kind).space? id = some grown ∧
      grown.pages = (sp.mapPages start k.backing.nextPage count perms kind true).pages ∧
      ∀ key < start, grown.regions[key]? = (sp.regions[key]?).map (leftPiece start key) := by
  let base := sp.mapPages start k.backing.nextPage count perms kind true
  have below := fun {key : Nat} (low : key < start) =>
    mapPages_regions_below sp start k.backing.nextPage count perms kind true nonzero (k := key) low
  have present : k.spaces[id]? = some sp := found
  simp only [StackGrowth.grow,beq_iff_eq,nonzero,ite_false,KernelData.space?,
    KernelData.mapFreshPages,KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,
    KernelData.modifySpace,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,present,Option.map_some]
  change ∃ grown, some (match base.regions[start]?,base.regions[start+count]? with
    | some added,some previous =>
        if !({added with wipeOnFork := previous.wipeOnFork} : AddressSpace.Region).mayMerge previous
        then base else
        {base with
          regions := (base.regions.erase (start+count)).insert start
            {added with wipeOnFork := previous.wipeOnFork, pageCount:=count+previous.pageCount}}
    | _,_ => base) = some grown ∧ _
  split
  · split
    · exact ⟨base,rfl,rfl,fun key low => below low⟩
    · refine ⟨_,rfl,rfl,fun key low => ?_⟩
      change ((base.regions.erase (start+count)).insert start _)[key]? = _
      rw [Std.TreeMap.getElem?_insert,if_neg (by rw [Nat.compare_eq_eq]; omega),Std.TreeMap.getElem?_erase,
        if_neg (by rw [Nat.compare_eq_eq]; omega)]
      exact below low
  · exact ⟨base,rfl,rfl,fun key low => below low⟩

private theorem advance_zero (kind : AddressSpace.BackingKind) (n : Nat) :
    (kind.advance 0).advance n = kind.advance n := by
  cases kind <;> simp [AddressSpace.BackingKind.advance]

private theorem leftPiece_mapping (start k : Nat) (r : AddressSpace.Region) (n : Nat) (data : AddressSpace.Page) :
    (leftPiece start k r).mapping n data = r.mapping n data := by
  unfold leftPiece
  split
  · rfl
  · simp only [AddressSpace.Region.slice,AddressSpace.Region.mapping,advance_zero]

/-- A stack growth keeps the mapping of every mapped page below its first page. -/
theorem grow_mapping_below {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace} (found : k.space? id = some sp)
    (start count : Nat) (perms : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) (nonzero : count ≠ 0) :
    ∃ grown, (StackGrowth.grow k id start count perms kind).space? id = some grown ∧
      ∀ P m, P < start → sp.mapping? P = some m → grown.mapping? P = some m := by
  obtain ⟨grown,atGrown,pages,regions⟩ := grow_space k id sp found start count perms kind nonzero
  refine ⟨grown,atGrown,fun P m low old => ?_⟩
  unfold AddressSpace.mapping? at old ⊢
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at old
  obtain ⟨data,atData,⟨f,r⟩,atRegion,rfl⟩ := old
  have page : grown.pages.get? P = some data := by
    rw [pages]
    unfold AddressSpace.mapPages
    rw [Std.TreeMap.get?_eq_getElem?,mapRegion_pages _ _ _ _ nonzero,ite_eq_right (by omega)]
    rwa [← Std.TreeMap.get?_eq_getElem?]
  unfold AddressSpace.region? at atRegion
  obtain ⟨entry,inside⟩ := Option.filter_eq_some_iff.mp atRegion
  have inside : P < f + r.pageCount := of_decide_eq_true inside
  obtain ⟨atF,fLe,maximal⟩ := (privconst% LinuxUserProofs.VM.StackGrowth LinuxUserProofs.VM.entryLE_spec)
    sp.regions P f r entry
  have region : grown.region? P = some (f,leftPiece start f r) := by
    unfold AddressSpace.region?
    rw [getEntryLE?_of_max _ (by rw [regions f (by omega),atF]; rfl) fLe]
    · have size : P < f + (leftPiece start f r).pageCount := by
        unfold leftPiece; split
        · exact inside
        · simp only [slice_pageCount]; omega
      simp [size]
    · intro key v at_ le
      rw [regions key (by omega)] at at_
      cases old : sp.regions[key]? with
      | none => rw [old] at at_; cases at_
      | some w => exact maximal key w old le
  simp only [Option.bind_eq_bind,page,region,Option.bind_some,leftPiece_mapping]
  rfl

/-- **A growth keeps the bytes below it.** Every readable byte on a page below the growth reads
the same after it: its mapping is kept, and its backing page was allocated before the growth. -/
theorem grow_readByte_below {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace} (found : k.space? id = some sp)
    (alloc : PtesAllocated sp k.backing) (start count : Nat) (perms : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) :
    ∃ grown, (StackGrowth.grow k id start count perms kind).space? id = some grown ∧
      ∀ x v, x / BackingStore.pageSize < start → sp.readByte? k.backing .read x = some v →
        grown.readByte? (StackGrowth.grow k id start count perms kind).backing .read x = some v := by
  by_cases zero : count = 0
  · subst count
    refine ⟨sp,by simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using found,fun x v _ old => ?_⟩
    simpa only [StackGrowth.grow,beq_self_eq_true,ite_true] using old
  obtain ⟨grown,atGrown,keeps⟩ := grow_mapping_below found start count perms kind zero
  refine ⟨grown,atGrown,fun x v low old => ?_⟩
  unfold AddressSpace.readByte? AddressSpace.resolve AddressSpace.mappingAt? at old ⊢
  cases m : sp.mapping? (x / BackingStore.pageSize) with
  | none => simp [m] at old
  | some mp =>
    rw [keeps _ mp low m]
    rw [m] at old
    cases bk : mp.backing with
    | none => simp [bk] at old
    | some page =>
      simp only [bk,Option.bind_some,Option.map_some] at old ⊢
      have allocated : page < k.backing.nextPage := by
        unfold AddressSpace.mapping? at m
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at m
        obtain ⟨data,atData,⟨f,r⟩,_,rfl⟩ := m
        exact alloc _ data page (by rwa [← Std.TreeMap.get?_eq_getElem?]) bk
      have old' : (if mp.permissions.allows .read = true then
          some (k.backing.read page (x % BackingStore.pageSize)) else none) = some v := old
      show (if mp.permissions.allows .read = true then
          some ((StackGrowth.grow k id start count perms kind).backing.read page (x % BackingStore.pageSize))
        else none) = some v
      rw [stackGrowth_read_below k id start count page (x % BackingStore.pageSize) perms kind allocated
        (Nat.mod_lt _ (by decide))]
      exact old'

/-- **A growth above the path keeps it.** -/
theorem growKeepsPath {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace} (found : k.space? id = some sp)
    (alloc : PtesAllocated sp k.backing) {start count : Nat} {perms : AddressSpace.Permissions}
    {kind : AddressSpace.BackingKind} {p : Nat} {name : UInt8}
    (literal : (sp.readPrefix k.backing .read p 3).bytes = [47,name,0])
    (above : p / BackingStore.pageSize < start ∧ (p+1) / BackingStore.pageSize < start ∧
      (p+1+1) / BackingStore.pageSize < start) :
    ∃ grown, (StackGrowth.grow k id start count perms kind).space? id = some grown ∧
      (grown.readPrefix (StackGrowth.grow k id start count perms kind).backing .read p 3).bytes = [47,name,0] := by
  obtain ⟨grown,atGrown,keeps⟩ := grow_readByte_below found alloc start count perms kind
  refine ⟨grown,atGrown,?_⟩
  obtain ⟨u0,b0,t0⟩ := ChildTrack.readPrefix_cons literal
  obtain ⟨u1,b1,t1⟩ := ChildTrack.readPrefix_cons t0
  obtain ⟨u2,b2,_⟩ := ChildTrack.readPrefix_cons t1
  simp only [AddressSpace.readPrefix,u0,u1,u2,Bool.not_true,Bool.false_eq_true,ite_false,
    keeps _ _ above.1 b0,keeps _ _ above.2.1 b1,keeps _ _ above.2.2 b2]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.OpenGrowPage
