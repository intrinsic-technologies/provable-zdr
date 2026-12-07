import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Mallocng.NtfWF

/-!
# `free`'s abstract heap: the slot leaves

`free(p)` (`src/malloc/mallocng/free.c`) first invalidates the slot's in-band header
(`p[-3] = 255`, `*(uint16_t *)(p - 2) = 0`); from then on the slot is in transit: neither a live
allocation nor free in the masks. `dropUser H p` is the abstract heap at that point: `H` without
its live allocations at `p`.

- `allocs_dropUser`: the live allocations are `H.allocs.filter (·.1 != p)`, `freeSpec`'s shape.
- `HeapWF.dropUser`: dropping slots keeps well-formedness (every slot clause is about a sublist,
  and the fields only shrink).
- `dropUser_transit`: the freed slot's key is gone, `NtfPre.transit`.
- `HeapMem.freeHeader`: the two header stores realise `dropUser H p`, given that every field of
  `dropUser H p` is apart from the three header bytes (A2's request: slot-header exclusivity).
-/

namespace ProvableZdr.Mallocng

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c (word Range NumDisjoint AllInjective KeptBytes)

/-- Whether a slot holds a live allocation. -/
def Occupant.isUser : Occupant → Bool
  | .user _ => true
  | .group _ => false

/-- **The heap with its live allocations at `p` dropped**: what `free(p)` leaves once it has
invalidated the slot's header. -/
def dropUser (H : HeapState) (p : BitVec 64) : HeapState :=
  { H with slots := H.slots.filter fun s => !(s.ptr == p && s.occ.isUser) }

section DropUser

variable {H : HeapState} {p : BitVec 64}

theorem dropUser_sublist : (dropUser H p).slots.Sublist H.slots := List.filter_sublist

theorem dropUser_slot_mem {s : Slot} (hs : s ∈ (dropUser H p).slots) : s ∈ H.slots :=
  dropUser_sublist.subset hs

/-- A nested group's slot stays. -/
theorem dropUser_group_mem {s : Slot} (hs : s ∈ H.slots) {c : BitVec 64} (hc : s.occ = .group c) :
    s ∈ (dropUser H p).slots := by
  refine List.mem_filter.2 ⟨hs, ?_⟩
  simp [hc, Occupant.isUser]

theorem slotsOf_dropUser_sublist (a : BitVec 64) :
    ((dropUser H p).slotsOf a).Sublist (H.slotsOf a) :=
  dropUser_sublist.filter _

/-- **The fields only shrink.** -/
theorem fields_dropUser {f : Field} (hf : f ∈ (dropUser H p).fields) : f ∈ H.fields := by
  unfold HeapState.fields at hf ⊢
  simp only [List.mem_append] at hf ⊢
  rcases hf with (((((((hs | hs) | hc) | har) | hme) | hfr) | hg) | hsl) | ht
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl hs)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hs)))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hc))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr har)))))
  · exact .inl (.inl (.inl (.inl (.inr hme))))
  · exact .inl (.inl (.inl (.inr hfr)))
  · exact .inl (.inl (.inr hg))
  · refine .inl (.inr ?_)
    unfold HeapState.slotFields at hsl ⊢
    obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.1 hsl
    exact List.mem_flatMap.2 ⟨s, dropUser_slot_mem hs, hfs⟩
  · refine .inr ?_
    unfold HeapState.tailFields at ht ⊢
    obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.1 ht
    obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.1 hfg
    exact List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2
      ⟨s, (slotsOf_dropUser_sublist g.addr).subset hs, hfs⟩⟩

theorem groupZoneFields_dropUser {f : Field} (hf : f ∈ (dropUser H p).groupZoneFields) :
    f ∈ H.groupZoneFields := by
  unfold HeapState.groupZoneFields at hf ⊢
  simp only [List.mem_append] at hf ⊢
  rcases hf with (hg | hsl) | ht
  · exact .inl (.inl hg)
  · refine .inl (.inr ?_)
    unfold HeapState.slotFields at hsl ⊢
    obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.1 hsl
    exact List.mem_flatMap.2 ⟨s, dropUser_slot_mem hs, hfs⟩
  · refine .inr ?_
    unfold HeapState.tailFields at ht ⊢
    obtain ⟨g, hg, hfg⟩ := List.mem_flatMap.1 ht
    obtain ⟨s, hs, hfs⟩ := List.mem_flatMap.1 hfg
    exact List.mem_flatMap.2 ⟨g, hg, List.mem_flatMap.2
      ⟨s, (slotsOf_dropUser_sublist g.addr).subset hs, hfs⟩⟩

/-- **The live allocations are `H`'s but those at `p`.** -/
theorem allocs_filter_aux (l : List Slot) :
    (l.filter fun s => !(s.ptr == p && s.occ.isUser)).filterMap (fun s => match s.occ with
      | .user n => some (s.ptr, n)
      | .group _ => none) =
    (l.filterMap (fun s => match s.occ with
      | .user n => some (s.ptr, n)
      | .group _ => none)).filter (·.1 != p) := by
  rw [List.filterMap_filter, List.filter_filterMap]
  congr 1
  funext s
  rcases s with ⟨owner, idx, ptr, hdr, offset, occ⟩
  cases occ with
  | user n =>
    by_cases hp : ptr = p
    · subst hp; simp [Occupant.isUser, Option.filter]
    · have hp' : (ptr == p) = false := by simpa using hp
      simp [Occupant.isUser, hp', Option.filter, hp]
  | group c => simp [Occupant.isUser]

/-- **The live allocations are `H`'s but those at `p`.** -/
theorem allocs_dropUser : (dropUser H p).allocs = H.allocs.filter (·.1 != p) :=
  allocs_filter_aux H.slots

theorem allocs_dropUser_sub {a : Range} (ha : a ∈ (dropUser H p).allocs) : a ∈ H.allocs := by
  rw [allocs_dropUser] at ha; exact (List.mem_filter.1 ha).1

/-- **The freed slot is in transit**: no slot of `g` at `idx` remains once the slot at `p` holding
`idx` is dropped (one slot per key). -/
theorem dropUser_transit {E : HeapEnv} (hwf : HeapWF E H) {s : Slot} (hs : s ∈ H.slots)
    (hp : s.ptr = p) (hu : s.occ.isUser = true) :
    ∀ t ∈ (dropUser H p).slots, t.owner = s.owner → t.idx ≠ s.idx := by
  intro t ht ho hi
  have htH := dropUser_slot_mem ht
  have hkey : (t.owner, t.idx) = (s.owner, s.idx) := by rw [ho, hi]
  have heq : t = s := inj_of_nodup_map hwf.slotKeys htH hs hkey
  subst heq
  have := (List.mem_filter.1 ht).2
  simp [hp, hu] at this

/-- **Dropping live allocations keeps well-formedness.** -/
theorem HeapWF.dropUser {E : HeapEnv} (hwf : HeapWF E H) (p : BitVec 64) :
    HeapWF E (dropUser H p) where
  init := hwf.init
  empty h := by
    obtain ⟨a, b, c, d, e⟩ := hwf.empty h
    exact ⟨a, b, c, by simp [Mallocng.dropUser, d], e⟩
  areaAligned := hwf.areaAligned
  areaRegion := hwf.areaRegion
  areasNodup := hwf.areasNodup
  issued := hwf.issued
  metasNodup := hwf.metasNodup
  availCount := hwf.availCount
  availMeta := hwf.availMeta
  metaOk := hwf.metaOk
  classBounds := hwf.classBounds
  reuseSafe := hwf.reuseSafe
  groupOk g hg := by
    obtain ⟨a, b, c⟩ := hwf.groupOk g hg
    refine ⟨a, b, fun h0 => ?_⟩
    obtain ⟨s, hs, hocc, rest⟩ := c h0
    exact ⟨s, dropUser_group_mem hs hocc, hocc, rest⟩
  slotOk s hs := hwf.slotOk s (dropUser_slot_mem hs)
  slotKeys := (dropUser_sublist.map _).nodup hwf.slotKeys
  ringClass := hwf.ringClass
  ringLinked := hwf.ringLinked
  freeLinked := hwf.freeLinked
  ringsNodup := hwf.ringsNodup
  ringTail := hwf.ringTail
  ringPartial := hwf.ringPartial
  offRing := hwf.offRing
  reserve := hwf.reserve
  reserveAligned := hwf.reserveAligned
  brkOk := hwf.brkOk
  regionsDisjoint := hwf.regionsDisjoint
  regionsLow := hwf.regionsLow
  regionsForeign := hwf.regionsForeign
  regionsCode := hwf.regionsCode
  regionsCtx := hwf.regionsCtx
  allocsApart a ha f hf := hwf.allocsApart a (allocs_dropUser_sub ha) f (fields_dropUser hf)
  allocsGroup a ha := hwf.allocsGroup a (allocs_dropUser_sub ha)
  groupZone f hf := hwf.groupZone f (groupZoneFields_dropUser hf)
  headerExcl g hg f hf := hwf.headerExcl g hg f (fields_dropUser hf)
  staticApart := hwf.staticApart
  regionsPos := hwf.regionsPos
  regionsAboveZero := hwf.regionsAboveZero
  regionsBelowTaskSize := hwf.regionsBelowTaskSize

/-- **The header stores realise `dropUser H p`**: `p[-3] = 255`, then `*(uint16_t *)(p - 2) = 0`,
when every field of `dropUser H p` is apart from the three header bytes. -/
theorem HeapMem.freeHeader {E : HeapEnv} {m : KernelData} (hmem : HeapMem E m H)
    (hinj : AllInjective m) (hp3 : 3 ≤ p.toNat) (hlow : p.toNat ≤ Memory.userLimit)
    (hex : ∀ f ∈ (dropUser H p).fields, NumDisjoint f.range (p - 3, 3)) :
    HeapMem E (memStore (memStore m (p - 3) (0xff : BitVec 8)) (p - 2) (0 : BitVec 16))
      (dropUser H p) := by
  have h1 : HeapMem E m (dropUser H p) :=
    ⟨fun f hf => hmem.fields f (fields_dropUser hf), hmem.rw, hmem.ctxRW⟩
  have e3 : (p - 3).toNat = p.toNat - 3 := by
    bv_omega
  have e2 : (p - 2).toNat = p.toNat - 2 := by
    bv_omega
  have kb := (KeptBytes.store m (p - 3) (0xff : BitVec 8)).trans
    (KeptBytes.store (memStore m (p - 3) (0xff : BitVec 8)) (p - 2) (0 : BitVec 16))
  have hinj' : AllInjective m := hinj
  refine ⟨fun f hf => (h1.fields f hf).of_kept hinj kb fun w hw => ?_,
    fun r hr hrw => ⟨kb.readable (h1.rw r hr hrw).1, kb.writable (h1.rw r hr hrw).2⟩,
    ⟨kb.readable h1.ctxRW.1, kb.writable h1.ctxRW.2⟩⟩
  have hd := hex f hf
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  simp only [NumDisjoint, Field.range] at hd ⊢
  rcases hw with rfl | rfl
  · refine ⟨?_, ?_⟩ <;> (try rw [e3]) <;> (try simp only [Nat.reduceDiv]) <;> omega
  · rw [e3] at hd; refine ⟨?_, ?_⟩ <;> (try rw [e2]) <;> (try simp only [Nat.reduceDiv]) <;> omega

end DropUser

end ProvableZdr.Mallocng
