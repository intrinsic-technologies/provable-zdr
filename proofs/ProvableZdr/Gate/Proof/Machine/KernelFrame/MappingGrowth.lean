import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import LinuxUserProofs.VM.StackGrowthMerge

namespace ProvableZdr.Gate.Proof.Fields.File7
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

def OmitsModel (k : KernelData) (sid : AddressSpaceId) : Prop :=
  ∀ sp, k.space? sid = some sp → ∀ pair ∈ sp.mappings.toList, ∀ page,
    pair.2.kind.filePage? = some page → page.file ≠ 7

/-- Region kinds retain the inode when clipping a VMA advances its file offset. -/
def regionFile (kind : AddressSpace.BackingKind) : Option FileId :=
  kind.filePage?.map (·.file)

private theorem advance_file (kind : AddressSpace.BackingKind) (n : Nat) :
    regionFile (kind.advance n) = regionFile kind := by
  cases kind <;> rfl

def MappedOmit (sp : AddressSpace) : Prop :=
  ∀ {p : Nat} {d : AddressSpace.Page}, sp.pages[p]? = some d →
    ∀ {f : Nat} {r : AddressSpace.Region}, sp.region? p = some (f,r) → regionFile r.kind ≠ some 7

private theorem region_entry {sp : AddressSpace} {p f : Nat} {r : AddressSpace.Region}
    (hit : sp.region? p = some (f,r)) :
    sp.regions[f]? = some r ∧ f ≤ p ∧ p < f+r.pageCount ∧
      ∀ k q, sp.regions[k]? = some q → k ≤ p → k ≤ f := by
  unfold AddressSpace.region? at hit
  obtain ⟨pred,bound⟩ := Option.filter_eq_some_iff.mp hit
  obtain ⟨found,lo,maximal⟩ := (privconst% LinuxUserProofs.VM.StackGrowth LinuxUserProofs.VM.entryLE_spec)
    _ _ _ _ pred
  exact ⟨found,lo,of_decide_eq_true bound,maximal⟩

private theorem piece_file {k f st n : Nat} {r q : AddressSpace.Region}
    (piece : (k,q) ∈ r.outside f st n) : regionFile q.kind = regionFile r.kind := by
  by_cases far : f+r.pageCount ≤ st ∨ st+n ≤ f
  · rw [VM.outside_of_apart r far] at piece
    cases List.mem_singleton.mp piece; rfl
  simp [AddressSpace.Region.outside,far] at piece
  rcases piece with left | right
  · rw [left.2.2]; apply advance_file
  · rw [right.2.2]; apply advance_file

/-- The materialized stack page supplies the winning region at the upper endpoint.
Pieces from earlier overlapping regions are overwritten in ascending key order. -/
private theorem map_end {sp : AddressSpace} {st n base : Nat} {perms kind f} {r : AddressSpace.Region}
    (pos : n ≠ 0) (owner : sp.region? (st+n) = some (f,r)) :
    ∃ q, (sp.mapPages st base n perms kind true).regions[st+n]? = some q ∧ regionFile q.kind = regionFile r.kind := by
  obtain ⟨found,lo,high,maximal⟩ := region_entry owner
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  obtain ⟨early,late,parts⟩ := List.append_of_mem mem
  have sorted := (Std.TreeMap.ordered_keys_toList (t := sp.regions)).imp (fun h => Nat.compare_eq_lt.mp h)
  rw [parts,List.pairwise_append] at sorted
  have laterKey (a : Nat × AddressSpace.Region) (aLate : a ∈ late) : st+n < a.1 := by
    have later := (List.pairwise_cons.mp sorted.2.1).1 a aLate
    have present : a ∈ sp.regions.toList := parts ▸ List.mem_append_right _ (List.mem_cons_of_mem _ aLate)
    have lookup := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present
    apply Nat.lt_of_not_ge
    intro notAfter
    exact (Nat.not_le_of_lt later) (maximal a.1 a.2 lookup notAfter)
  have rightPiece : ∃ q, (st+n,q) ∈ r.outside f st n := by
    by_cases eq : f = st+n
    · subst f
      exact ⟨r,by rw [VM.outside_of_apart r (Or.inr (Nat.le_refl _))]; simp⟩
    · have overlap : ¬(f+r.pageCount ≤ st ∨ st+n ≤ f) := by omega
      simp [AddressSpace.Region.outside,overlap,show st+n < f+r.pageCount from high]
  obtain ⟨q,member⟩ := rightPiece
  refine ⟨q,?_,piece_file member⟩
  unfold AddressSpace.mapPages
  rw [VM.mapRegion_regions _ _ _ _ pos, Std.TreeMap.getElem?_insert]
  simp only [Nat.compare_eq_eq,show st ≠ st+n by omega,↓reduceIte,parts,List.flatMap_append,
    List.flatMap_cons,List.foldl_append]
  rw [VM.getElem?_foldl_insert_of_not_mem]
  · apply VM.getElem?_foldl_insert_of_unique _ _ member
    intro v piece
    by_cases apart : f+r.pageCount ≤ st ∨ st+n ≤ f
    · rw [VM.outside_of_apart r apart] at member piece
      exact congrArg Prod.snd ((List.mem_singleton.mp piece).trans (List.mem_singleton.mp member).symm)
    · simp [AddressSpace.Region.outside,apart,high,show st+n ≠ f by omega] at member piece
      first | exact piece.trans member.symm | grind
  · rintro ⟨k,v⟩ member eq
    obtain ⟨⟨j,prior⟩,lateMem,frag⟩ := List.mem_flatMap.mp member
    have bound := laterKey _ lateMem
    have ord := (VM.mem_outside frag).2.1
    dsimp only at eq bound ord
    omega

private abbrev clipped := (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.keptRegion)

/-- At the two ends of a stack growth, any surviving region has a safe inode.
Below and above those ends the page table is unchanged and each region retains
its kind. A left-hand region can be clipped at the growth start. -/
private structure StackUpdate (sp dst : AddressSpace) (st n : Nat) : Prop where
  startSafe : ∃ r, dst.regions[st]? = some r ∧ regionFile r.kind ≠ some 7
  middle : ∀ k r, dst.regions[k]? = some r → st < k → k < st+n → False
  endSafe : ∀ r, dst.regions[st+n]? = some r → regionFile r.kind ≠ some 7
  away : ∀ k, k < st ∨ st+n < k → dst.regions[k]? = (sp.regions[k]?).map (clipped st k)
  pages : ∀ k, ¬(st ≤ k ∧ k < st+n) → dst.pages[k]? = sp.pages[k]?

private theorem StackUpdate.omits {sp dst st n} (upd : StackUpdate sp dst st n) (old : MappedOmit sp) :
    MappedOmit dst := by
  intro p d page f r selected
  obtain ⟨hit,low,high,maximal⟩ := region_entry selected
  obtain ⟨added,atStart,safe⟩ := upd.startSafe
  by_cases same : f = st
  · subst f; cases Option.some.inj (hit.symm.trans atStart); exact safe
  by_cases endKey : f = st+n
  · subst f; exact upd.endSafe _ hit
  have separated : f < st ∨ st+n < f := by
    by_cases before : f < st
    · exact Or.inl before
    · exact Or.inr (Nat.lt_of_not_ge fun le => upd.middle f r hit (by omega) (by omega))
  have align : f < st → p < st := fun lt => Nat.lt_of_not_ge (fun le => by have := maximal st added atStart le; omega)
  have outside : ¬(st ≤ p ∧ p < st+n) := by rcases separated with lo | hi <;> first | have := align lo; omega | omega
  rw [upd.pages _ outside] at page
  rw [upd.away _ separated] at hit
  obtain ⟨prior,base,rfl⟩ := Option.map_eq_some_iff.mp hit
  have oldMax (k : Nat) (q : AddressSpace.Region) (present : sp.regions[k]? = some q) (le : k ≤ p) : k ≤ f := by
    by_cases kf : k ≤ f
    · exact kf
    have apart : k < st ∨ st+n < k := by
      rcases separated with lo | hi
      · exact Or.inl (by have := align lo; omega)
      · exact Or.inr (by omega)
    apply maximal k (clipped st k q) _ le
    rw [upd.away _ apart,present]; rfl
  have cover : p < f+prior.pageCount := by
    unfold clipped at high
    change p < f+(if f < st then {prior with pageCount := min prior.pageCount (st-f)} else prior).pageCount at high
    split at high <;> (try dsimp only at high) <;> omega
  have selected0 : sp.region? p = some (f,prior) := by
    simp only [AddressSpace.region?,VM.getEntryLE?_of_max _ base low oldMax,Option.filter_some,
      decide_eq_true cover,↓reduceIte]
  have was := old page selected0
  change regionFile (if f < st then {prior with pageCount := min prior.pageCount (st-f)} else prior).kind ≠ _
  split <;> exact was

private theorem update_map {sp : AddressSpace} {st n backing : Nat} {perms kind f} {r : AddressSpace.Region}
    (nz : n ≠ 0) (owner : sp.region? (st+n) = some (f,r)) (oldSafe : regionFile r.kind ≠ some 7)
    (safe : regionFile kind ≠ some 7) : StackUpdate sp (sp.mapPages st backing n perms kind true) st n := by
  let added : AddressSpace.Region := {pageCount := n,permissions := perms,kind,growsDown := true}
  have owns : VM.Owns (sp.mapPages st backing n perms kind true) st added := VM.owns_mapRegion_new _ _ added _ (Nat.pos_of_ne_zero nz)
  refine ⟨⟨added,owns.1,safe⟩,?_,?_,?_,?_⟩
  · intro k q present lo hi
    obtain before | after := owns.2.2 k q present (Nat.ne_of_gt lo)
    · omega
    · change st+n ≤ k at after; omega
  · intro q hit
    obtain ⟨last,found,file⟩ := map_end (base := backing) (perms := perms) (kind := kind) nz owner
    cases Option.some.inj (hit.symm.trans found); exact file ▸ oldSafe
  · intro k apart
    exact (privconst% LinuxUserProofs.VM.StackGrowthMerge LinuxUserProofs.VM.mapPages_kept_region)
      _ _ _ _ _ _ _ _ nz apart
  · intro p outside
    unfold AddressSpace.mapPages
    rw [VM.mapRegion_pages _ _ _ _ nz,ite_eq_right outside]

private theorem StackUpdate.merge {sp base st n} (upd : StackUpdate sp base st n) (extended : AddressSpace.Region)
    (safe : regionFile extended.kind ≠ some 7) (nz : n ≠ 0) :
    StackUpdate sp {base with regions := (base.regions.erase (st+n)).insert st extended} st n := by
  refine ⟨⟨extended,by simp,safe⟩,?_,?_,?_,upd.pages⟩
  · intro k r present lo hi
    apply upd.middle k r _ lo hi
    simpa only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
      show st ≠ k by omega,show st+n ≠ k by omega,↓reduceIte] using present
  · intro r present
    simp only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
      show st ≠ st+n by omega,↓reduceIte] at present
    contradiction
  · intro k apart
    simp only [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,Nat.compare_eq_eq,
      show st ≠ k by rcases apart with h|h <;> omega,show st+n ≠ k by rcases apart with h|h <;> omega,↓reduceIte]
    exact upd.away _ apart

def SpaceMappedOmit (k : KernelData) (sid : AddressSpaceId) : Prop :=
  ∀ sp, k.space? sid = some sp → MappedOmit sp

private theorem stack_mapped_upper {k sid} (old : SpaceMappedOmit k sid) {id st n} {m : AddressSpace.Mapping}
    (upper : k.mappingAt? id ((st+n) * BackingStore.pageSize) = some m) :
    SpaceMappedOmit (StackGrowth.grow k id st n m.permissions m.kind) sid := by
  intro dst got
  by_cases zero : n = 0
  · exact old dst (by simpa [StackGrowth.grow,zero] using got)
  change (StackGrowth.grow k id st n m.permissions m.kind).spaces[sid]? = some dst at got
  simp only [StackGrowth.grow,beq_iff_eq,zero,↓reduceIte,KernelData.mapFreshPages,KernelData.modifySpace,
    Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i eq
    obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
    rw [ite_eq_left eq] at got
    change ((k.spaces[id]?).map _).map _ = some dst at got
    obtain ⟨base,first,last⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨sp,found,rfl⟩ := Option.map_eq_some_iff.mp first
    have priorOmit : MappedOmit sp := old sp found
    change k.space? id = some sp at found
    simp only [KernelData.mappingAt?, found, Option.bind_some, AddressSpace.mappingAt?,
      Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] at upper
    unfold AddressSpace.mapping? at upper
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at upper
    obtain ⟨d, data, ⟨f,r⟩, owner, rfl⟩ := upper
    have update := update_map (backing := (k.allocateZeroed n).1) (perms := r.permissions)
      (kind := r.kind.advance (st + n - f)) zero owner (priorOmit data owner)
      (by rw [advance_file]; exact priorOmit data owner)
    dsimp only at last
    split at last <;> try exact last ▸ update.omits priorOmit
    rename_i added previous atStart atEnd
    split at last <;> try exact last ▸ update.omits priorOmit
    subst dst
    apply (update.merge _ _ zero).omits priorOmit
    obtain ⟨a,hit,safe⟩ := update.startSafe
    cases Option.some.inj (hit.symm.trans atStart); exact safe
  · exact old _ got

theorem stack_mapped {k sid} (old : SpaceMappedOmit k sid) {id limits addr st n perm kind}
    (outcome : StackGrowth.outcome k id limits addr = .grows st n perm kind) :
    SpaceMappedOmit (StackGrowth.grow k id st n perm kind) sid := by
  unfold StackGrowth.outcome at outcome
  cases found : k.space? id with
  | none => simp [found] at outcome
  | some sp =>
    rw [found] at outcome
    (try dsimp only at outcome); split at outcome <;> try contradiction
    (try dsimp only at outcome); split at outcome <;> try contradiction
    rename_i upper m above
    (try dsimp only at outcome); split at outcome <;> try contradiction
    (try dsimp only at outcome); split at outcome <;> try contradiction
    cases outcome
    apply stack_mapped_upper (m := m) old
    obtain ⟨mapping,positive,_⟩ := (VM.entryGT_iff _ _ _ _).mp above
    rw [LinuxUserProofs.Memory.getElem?_mappings] at mapping
    have finish : addr / BackingStore.pageSize + (upper - addr / BackingStore.pageSize) = upper := by omega
    simpa only [KernelData.mappingAt?, found, Option.bind_some, AddressSpace.mappingAt?,
      Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize), finish] using mapping

theorem mapped_iff {k sid} : OmitsModel k sid ↔ SpaceMappedOmit k sid := by
  constructor
  · intro old sp found p d data f r region file
    have hit : sp.mappings[p]? = some (r.mapping (p-f) d) := by
      rw [LinuxUserProofs.Memory.getElem?_mappings]
      simp [AddressSpace.mapping?,region,data]
    have bad : regionFile ((r.mapping (p-f) d).kind) = some 7 := (advance_file _ _).trans file
    obtain ⟨pg,page,eq⟩ := Option.map_eq_some_iff.mp bad
    exact old _ found (p,_) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hit) _ page eq
  · rintro old sp found ⟨p,m⟩ mem pg page file
    have hit := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    change sp.mappings[p]? = some m at hit
    rw [LinuxUserProofs.Memory.getElem?_mappings] at hit
    unfold AddressSpace.mapping? at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨d,data,⟨f,r⟩,region,rfl⟩ := hit
    apply old _ found data region
    rw [← advance_file r.kind (p-f)]
    exact Option.map_eq_some_iff.mpr ⟨pg,page,file⟩

theorem MappedOmit.setPage {sp : AddressSpace} (old : MappedOmit sp) (p data) :
    MappedOmit (sp.setPage p data) := by
  intro q d hit f r region
  change (sp.pages.modify p _)[q]? = some d at hit
  rw [Std.TreeMap.getElem?_modify] at hit
  split at hit
  · rename_i eq
    obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
    obtain ⟨_,was,_⟩ := Option.map_eq_some_iff.mp hit
    exact old was region
  · exact old hit region

theorem SpaceMappedOmit.modify {k sid} (old : SpaceMappedOmit k sid) (id : AddressSpaceId)
    (f : AddressSpace → AddressSpace) (safe : id = sid → ∀ sp, MappedOmit sp → MappedOmit (f sp)) :
    SpaceMappedOmit (k.modifySpace id f) sid := by
  intro sp got
  change (k.spaces.modify id f)[sid]? = some sp at got
  rw [Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i eq
    obtain ⟨prior, lookup, rfl⟩ := Option.map_eq_some_iff.mp got
    obtain rfl := Std.LawfulEqCmp.eq_of_compare eq
    exact safe rfl _ (old _ lookup)
  · exact old _ got


theorem grows_omits {k u sid} (g : KernelFrame.Grows k u) (old : OmitsModel k sid) : OmitsModel u sid :=
  mapped_iff.mpr (g.induct_state (mapped_iff.mp old) (fun _ _ _ _ _ upper h => stack_mapped_upper h upper))

/-- Every inode-7 mapping outside init's distinguished address space has a non-init
owner that still holds the address space as a kernel resource. -/
def ModelMappingOwned (k : KernelData) : Prop :=
  ∀ sid sp, k.space? sid = some sp → ∀ pair ∈ sp.mappings.toList, ∀ page,
    pair.2.kind.filePage? = some page → page.file = 7 →
      sid = ⟨0⟩ ∨ ∃ tid t, tid ≠ pid1 ∧ k.task? tid = some t ∧ t.space = sid ∧ t.holdsResources = true

theorem grows_owned {k u} (growth : KernelFrame.Grows k u) (old : ModelMappingOwned k) : ModelMappingOwned u := by
  intro sid sp hit pair mem page kind file
  by_cases init : sid = ⟨0⟩
  · exact .inl init
  right
  apply Classical.byContradiction
  intro missing
  have absent : OmitsModel k sid := by
    intro before row m inside pg tag model
    rcases old sid before row m inside pg tag model with zero | owner
    · exact init zero
    · exact missing (by simpa only [KernelData.task?, growth.quiet.tasks] using owner)
  exact grows_omits growth absent sp hit pair mem page kind file

end ProvableZdr.Gate.Proof.Fields.File7
