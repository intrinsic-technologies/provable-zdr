import ProvableZdr.Mallocng.SlotInstall

/-! Installing an occupied user slot once the lifted stores have prepared its header and tail. -/

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint)

private theorem payloadSite {E H g s n} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (live : s.occ = .user n) : SlotInterior g s.idx (s.ptr,n) := by
  have ptr := geom.ptrNat wf hg
  obtain ⟨first, last⟩ := geom.inSlot
  have length := (geom.user n live).1
  constructor <;> dsimp only <;> omega

/-- Each new field belongs to the writable interior or repeats its permanent
boundary check. Every new field is also disjoint from the returned user buffer. -/
private theorem newField {E H g s n f} (wf : HeapWF E H) (hg : g ∈ H.metas)
    (geom : SlotGeom g s) (live : s.occ = .user n)
    (field : f ∈ HeapState.slotFieldsOf s ∨ f ∈ HeapState.tailFieldsOf g s) :
    (f ∈ H.fields ∨ SlotInterior g s.idx f.range) ∧ NumDisjoint (s.ptr,n) f.range := by
  have ptr := geom.ptrNat wf hg
  have endAt := geom.endNat wf hg
  obtain ⟨beginAt, endBound⟩ := geom.inSlot
  have length := (geom.user n live).1
  rcases field with header | tail
  · obtain ⟨site, before⟩ := geom.headerFieldSite wf hg header
    exact ⟨site, .inr before⟩
  · simp only [HeapState.tailFieldsOf, live, List.mem_append] at tail
    rcases tail with check | reserved
    · split at check
      · contradiction
      · rename_i nz
        obtain rfl := List.mem_singleton.mp check
        have atByte := AllocSlot.end_sentinel (Nat.pos_of_ne_zero nz)
        change (HeapState.slotEnd g s.idx).toNat - s.ptr.toNat - n ≠ 0 at nz
        constructor
        · right; constructor <;> dsimp only [Field.range] <;> rw [atByte] <;> omega
        · left; dsimp only [Field.range]; omega
    · split at reserved
      · rename_i large
        change 5 ≤ (HeapState.slotEnd g s.idx).toNat - s.ptr.toNat - n at large
        have sub4 : (HeapState.slotEnd g s.idx - 4).toNat = (HeapState.slotEnd g s.idx).toNat - 4 := by bv_omega
        have sub5 : (HeapState.slotEnd g s.idx - 5).toNat = (HeapState.slotEnd g s.idx).toNat - 5 := by bv_omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at reserved
        rcases reserved with rfl | rfl <;> constructor
        all_goals first
          | (right; constructor <;> dsimp only [Field.range] <;> omega)
          | (left; dsimp only [Field.range]; omega)
      · contradiction

/-- Inserting the freshly framed user slot preserves all clauses of the heap invariant.
The rule applies to mapped, nested and dedicated groups. -/
theorem HeapWF.addUser {E H g s n} (wf : HeapWF E H) (hg : g ∈ H.metas) (owner : g.addr = s.owner)
    (geom : SlotGeom g s) (live : s.occ = .user n)
    (vacant : ∀ t ∈ H.slots, g.addr = t.owner → s.idx ≠ t.idx) : HeapWF E (H.addSlot s) := by
  have payload := payloadSite wf hg geom live
  obtain ⟨root, _, prov, reg, incl⟩ := wf.groupRoot g hg
  refine { wf with
    empty := ?_, groupOk := ?_, slotOk := ?_, slotKeys := ?_
    allocsApart := ?_, allocsGroup := ?_, groupZone := ?_, headerExcl := ?_ }
  · intro init
    have nil := (wf.empty init).2.1
    rw [nil] at hg; contradiction
  · intro h hh
    obtain ⟨aligned, mapped, nested⟩ := wf.groupOk h hh
    refine ⟨aligned, mapped, fun zero => ?_⟩
    obtain ⟨t, ht, rest⟩ := nested zero
    exact ⟨t, List.mem_cons_of_mem _ ht, rest⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨g, hg, owner, geom⟩
    · exact wf.slotOk t ht
  · apply List.nodup_cons.mpr
    refine ⟨?_, wf.slotKeys⟩
    intro mem
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp mem
    exact vacant t ht (owner.trans (congrArg Prod.fst eq).symm) (congrArg Prod.snd eq).symm
  · intro a ha f hf
    rw [HeapState.addSlot_allocs live] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases HeapState.addSlot_fieldCases wf hg owner hf with old | fresh
      · exact (wf.vacantRangeApart hg geom.idxLe payload vacant f old).symm
      · exact (newField wf hg geom live fresh).2
    · rcases HeapState.addSlot_fieldCases wf hg owner hf with old | fresh
      · exact wf.allocsApart a ha f old
      · rcases (newField wf hg geom live fresh).1 with old | site
        · exact wf.allocsApart a ha f old
        · exact wf.vacantRangeAllocs hg geom.idxLe site vacant a ha
  · intro a ha
    rw [HeapState.addSlot_allocs live] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, reg, ⟨root.addr, rfl⟩, (geom.userWithin wf hg live).trans incl⟩
    · exact wf.allocsGroup a ha
  · intro f hf
    rcases HeapState.addSlot_zoneCases wf hg owner hf with old | hdr | tail
    · exact wf.groupZone f old
    · exact ⟨_, reg, ⟨root.addr, rfl⟩, (geom.headerWithin wf hg hdr).trans incl⟩
    · exact ⟨_, reg, ⟨root.addr, rfl⟩, (geom.tailWithin wf hg tail).trans incl⟩
  · intro h hh f hf
    rcases HeapState.addSlot_fieldCases wf hg owner hf with old | fresh
    · exact wf.headerExcl h hh f old
    · rcases (newField wf hg geom live fresh).1 with old | site
      · exact wf.headerExcl h hh f old
      · right
        have old := HeapState.mem_fields_group (H := H) hh (f := ⟨h.group, 8, h.addr⟩)
          (by simp [HeapState.groupFieldsOf])
        exact (wf.vacantRangeApart hg geom.idxLe site vacant _ old).symm

/-- After the in-band stores, the old invariant supplies every old field and the
group's mapped pages. Only the new header and tail values come from the stores. -/
theorem HeapInv.addUser {E H m m' g s n W} (inv : HeapInv E m H) (hg : g ∈ H.metas)
    (owner : g.addr = s.owner) (geom : SlotGeom g s) (live : s.occ = .user n)
    (vacant : ∀ t ∈ H.slots, g.addr = t.owner → s.idx ≠ t.idx)
    (inj : ProvableZdr.Llama2c.AllInjective m) (writes : ProvableZdr.Llama2c.KeptBytes m m' W)
    (inside : ∀ w ∈ W, SlotInterior g s.idx w)
    (header : ∀ f ∈ HeapState.slotFieldsOf s, f.Holds m')
    (tail : ∀ f ∈ HeapState.tailFieldsOf g s, f.Holds m') :
    HeapInv E m' (H.addSlot s) ∧ NewAlloc E m' H (H.addSlot s) s.ptr n ∧
      BytesKept m m' H.allocs := by
  obtain ⟨wf, mem, data⟩ := inv
  obtain ⟨root, _, prov, reg, incl⟩ := wf.groupRoot g hg
  have low {w : Range} (site : SlotInterior g s.idx w) : w.1.toNat + w.2 ≤ Memory.userLimit := by
    have stop := site.stop
    have upper : g.stride * (s.idx + 1) ≤ g.stride * (g.lastIdx + 1) :=
      Nat.mul_le_mul_left g.stride (Nat.succ_le_succ geom.idxLe)
    have bound := wf.extentLow hg
    omega
  have old := mem.frame inj writes fun w hw => ⟨low (inside w hw),
    wf.vacantRangeApart hg geom.idxLe (inside w hw) vacant⟩
  have mem' : HeapMem E m' (H.addSlot s) := by
    refine ⟨fun f hf => ?_, old.rw, old.ctxRW⟩
    rcases HeapState.addSlot_fieldCases wf hg owner hf with oldField | hdr | endField
    · exact old.fields f oldField
    · exact header f hdr
    · exact tail f endField
  have sub := (geom.userWithin wf hg live).trans incl
  have rw := old.rw _ reg rfl
  refine ⟨⟨wf.addUser hg owner geom live vacant, mem', (data.of_kept writes).congr rfl rfl rfl rfl⟩,
    ⟨?_, HeapState.addSlot_allocs live, rw.1.sub sub.1 sub.2, rw.2.sub sub.1 sub.2⟩, ?_⟩
  · intro zero
    have ptr := geom.ptrNat wf hg
    rw [zero] at ptr; change 0 = _ at ptr; omega
  · intro a ha i hi
    obtain ⟨r, hr, _, _, finish⟩ := wf.allocsGroup a ha
    have ar := wf.regionsLow r hr
    have limit : a.1.toNat + a.2 ≤ Memory.userLimit := by omega
    have atByte := toNat_add_ofNat limit hi
    apply writes.bytes _ (by omega)
    intro w hw
    apply inj.apart (by omega) (low (inside w hw))
    have apart := wf.vacantRangeAllocs hg geom.idxLe (inside w hw) vacant a ha
    unfold NumDisjoint at apart ⊢
    dsimp only
    omega


end ProvableZdr.Mallocng
