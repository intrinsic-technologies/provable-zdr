import ProvableZdr.Mallocng.AllocMeta.CallMem
import ProvableZdr.Llama2c.Basic.Space.Budget

/-!
# `mprotect` of the reserve page, on the address space

`alloc_meta` makes the first page of its reserve read-write with `mprotect(p, 4096, 3)`. Every
reply leaves the address space with its regions positive and ordered (`RegionsOk`, kept by the
splits and the permission change: `RegionsOk.splitAt`, `RegionsOk.protectPages`), every byte at its
location, at most one more writable page (`wp_protect_le`), and the page still private anonymous;
a zero result made it read-write, any other is an `errno` other than `ENOSYS` (`mprotect_reserve`).
-/

namespace ProvableZdr.Llama2c.Basic.Space

open LinuxUser LinuxUserProofs X86Proofs LinuxUserProofs.Memory.Regions
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

theorem mem_insert_toList {t : Std.TreeMap Nat AddressSpace.Region compare} {k : Nat}
    {v : AddressSpace.Region} {e : Nat × AddressSpace.Region} (h : e ∈ (t.insert k v).toList) :
    e = (k, v) ∨ e ∈ t.toList := by
  have := (Std.TreeMap.toList_insert_perm (t := t) (k := k) (v := v)).mem_iff.mp h
  rcases List.mem_cons.mp this with rfl | h'
  · exact .inl rfl
  · exact .inr (List.mem_filter.mp h').1

theorem RegionsOk.splitAt {s : AddressSpace} (h : RegionsOk s) (cut : Nat) :
    RegionsOk (s.splitAt cut) := by
  refine ⟨?_, (Regions.splitAt s cut h.2).1⟩
  unfold AddressSpace.splitAt
  cases hr : s.region? cut with
  | none => exact h.1
  | some e =>
    obtain ⟨first, region⟩ := e
    obtain ⟨em, lo, hi⟩ := region?_eq_some s cut _ hr
    dsimp only at lo hi ⊢
    split
    · exact h.1
    · rename_i ne
      have ne' : cut ≠ first := fun e => ne (by simp [e])
      intro x hx
      rcases mem_insert_toList hx with rfl | hx
      · simp only [AddressSpace.Region.slice]; omega
      rcases mem_insert_toList hx with rfl | hx
      · simp only [AddressSpace.Region.slice]; omega
      · exact h.1 x hx

theorem RegionsOk.splitRange {s : AddressSpace} (h : RegionsOk s) (start count : Nat) :
    RegionsOk (s.splitRange start count) := by
  unfold AddressSpace.splitRange
  split
  · exact h
  · exact (h.splitAt _).splitAt _

theorem RegionsOk.protectPages {s : AddressSpace} (h : RegionsOk s) (start count : Nat)
    (p : AddressSpace.Permissions) : RegionsOk (s.protectPages start count p) := by
  refine ⟨?_, Regions.protectOrdered s start count p h.2⟩
  unfold AddressSpace.protectPages AddressSpace.modifyRegions
  dsimp only
  split
  · exact h.1
  · have h1 : RegionsOk (if (s.region? start).any (fun x => ({ x.2 with permissions := p } : AddressSpace.Region) != x.2)
        then s.splitAt start else s) := by split <;> first | exact h.splitAt _ | exact h
    have h2 := (show ∀ s' : AddressSpace, RegionsOk s' → RegionsOk (if (s'.region? (start + count)).any
        (fun x => ({ x.2 with permissions := p } : AddressSpace.Region) != x.2)
        then s'.splitAt (start + count) else s') from fun s' hs' => by
          split <;> first | exact hs'.splitAt _ | exact hs') _ h1
    intro x hx
    rw [Std.TreeMap.toList_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := h2.1 y hy
    dsimp only; split <;> exact this

namespace Budget

theorem wp_splitRange (s : AddressSpace) (start count : Nat) (ord : Regions.Ordered s) :
    wp (s.splitRange start count) = wp s := by
  unfold AddressSpace.splitRange
  split
  · rfl
  · rw [wp_splitAt _ _ (Regions.splitAt s start ord).1, wp_splitAt _ _ ord]

end Budget

/-- The address space after a change of one space, for the current task's. -/
theorem space_modify {k : KernelData} {t : Task} {sp : AddressSpace} (cur : k.currentTask? = some t)
    (found : k.space? t.space = some sp) (f : AddressSpace → AddressSpace) :
    Memory.space (k.modifySpace t.space f) = f sp ∧
      (k.modifySpace t.space f).currentSpace? = some (f sp) := by
  have ct : (k.modifySpace t.space f).currentTask? = some t := cur
  have sel : (k.modifySpace t.space f).space? t.space = some (f sp) :=
    ProvableZdr.Llama2c.Musl.Mman.modify_space_some found f
  have cs : (k.modifySpace t.space f).currentSpace? = some (f sp) := by
    simp only [KernelData.currentSpace?, ct, Option.bind_some, sel]
  exact ⟨by simp only [Memory.space, cs, Option.getD_some], cs⟩

/-- An `mprotect` effect, normalized: the permissions of a prefix of `n` requested pages changed,
then possibly the range split; the result 0 or an `errno` other than `ENOSYS`. -/
theorem mprotect_normal {k : KernelData} {sid : AddressSpaceId} {sp : AddressSpace}
    {a : Mprotect.Arguments} {choice : RangeChoice (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)}
    {eff : Syscalls.Effect} (he : Mprotect.effect k sid sp a choice = eff)
    (hv : Mprotect.validate a = none) (hl : (a.length == 0) = false) :
    ∃ n, ∃ split : Bool, n ≤ Range.pageCount a.length ∧
      eff.kernel = (if split then (Mprotect.protect k sid a n).modifySpace sid
          (·.splitRange (a.address.toNat / BackingStore.pageSize) (Range.pageCount a.length))
        else Mprotect.protect k sid a n) ∧
      (eff.value = 0 ∨ ∃ e : Errno, e ≠ Errno.ENOSYS ∧ eff.value = e.result) := by
  have avail : Mprotect.availablePages sp a ≤ Range.pageCount a.length := by
    unfold Mprotect.availablePages mappedPrefix
    rw [Std.TreeMap.foldl_eq_foldl_toList]
    apply List.foldlRecOn (motive := fun n => n ≤ Range.pageCount a.length)
    · omega
    · intro n ih e _
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        omega
      · exact ih
  unfold Mprotect.effect at he
  rw [hv] at he
  simp only [hl, Bool.false_eq_true, ↓reduceIte] at he
  cases choice with
  | complete =>
    cases he
    refine ⟨_, false, avail, rfl, ?_⟩
    simp only [Syscalls.Effect.returning]
    split
    · exact .inl rfl
    · split
      · exact .inr ⟨Errno.EACCES, by decide, rfl⟩
      · exact .inr ⟨Errno.ENOMEM, by decide, rfl⟩
  | failed err processed allowed =>
    have notEnosys : err ≠ Errno.ENOSYS := by
      intro eq
      subst err
      have excluded : Mprotect.failureErrnos.contains Errno.ENOSYS = false := by decide
      simp only [Mprotect.mayFailWith, hv, Option.isSome_none, hl, excluded, Bool.false_or,
        Bool.false_eq_true] at allowed
    cases he
    exact ⟨processed.val, err == Errno.ENOMEM || err == Errno.EINVAL,
      Nat.le_trans processed.property avail, rfl, .inr ⟨err, notEnosys, rfl⟩⟩

/-- `errno`'s value of a raw error result. -/
theorem errno_of_result (e : Errno) :
    Musl.ErrorResult e.result ∧ (-e.result).setWidth 32 = BitVec.ofNat 32 e.val := by
  obtain ⟨v, h1, h2⟩ := e
  have hv : (Errno.result ⟨v, h1, h2⟩).toNat = 2 ^ 64 - v := by
    unfold Errno.result; rw [BitVec.toNat_ofInt]; simp only [Int.ofNat_eq_natCast]; omega
  constructor
  · unfold Musl.ErrorResult
    rw [BitVec.lt_def, hv]
    change 18446744073709547520 < 2 ^ 64 - v
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_neg, hv, BitVec.toNat_ofNat]
    dsimp only
    have : (2 ^ 64 - (2 ^ 64 - v)) % 2 ^ 64 = v := by omega
    rw [this]

/-- **`mprotect` of `n ≤ 1` pages at page `start`**, on the address space: positive ordered regions,
at most one more writable page, every mapping the old one or the old one with the new
permissions (the same inside the page for a zero result), the same outside the page. -/
theorem mprotect_space {k : KernelData} {t : Task} {sp : AddressSpace} (cur : k.currentTask? = some t)
    (found : k.space? t.space = some sp) (ok : RegionsOk sp) {a : Mprotect.Arguments}
    {choice : RangeChoice (Mprotect.availablePages sp a) (Mprotect.mayFailWith a)} {eff : Syscalls.Effect}
    (he : Mprotect.effect k t.space sp a choice = eff) (hv : Mprotect.validate a = none)
    (hl : (a.length == 0) = false) (h1 : Range.pageCount a.length = 1) :
    ∃ sp', eff.kernel.currentSpace? = some sp' ∧ Memory.space eff.kernel = sp' ∧ RegionsOk sp' ∧
      Budget.wp sp' ≤ Budget.wp sp + 1 ∧ sp'.programBreak = sp.programBreak ∧
      eff.kernel = { k with spaces := eff.kernel.spaces } ∧
      (∀ x, sp'.mappingAt? x = sp.mappingAt? x ∨
        sp'.mappingAt? x = (sp.mappingAt? x).map fun m => { m with permissions := a.permissions }) ∧
      (∀ x, Outside (a.address.toNat / BackingStore.pageSize) 1 x → sp'.mappingAt? x = sp.mappingAt? x) ∧
      (eff.value = 0 → ∀ x, ¬ Outside (a.address.toNat / BackingStore.pageSize) 1 x →
        sp'.mappingAt? x = (sp.mappingAt? x).map fun m => { m with permissions := a.permissions }) ∧
      (eff.value = 0 ∨ ∃ e : Errno, e ≠ Errno.ENOSYS ∧ eff.value = e.result) := by
  obtain ⟨n, split, hn, hk, hval⟩ := mprotect_normal he hv hl
  rw [h1] at hn
  let st := a.address.toNat / BackingStore.pageSize
  let sp₁ := sp.protectPages st n a.permissions
  have hp := space_modify cur found (·.protectPages st n a.permissions)
  have ok₁ : RegionsOk sp₁ := ok.protectPages _ _ _
  have wp₁ : Budget.wp sp₁ ≤ Budget.wp sp + 1 := by
    have := Budget.wp_protect_le sp st n a.permissions ok.2
    change Budget.wp (sp.protectPages st n a.permissions) ≤ _; omega
  have rel₁ : ∀ x, sp₁.mappingAt? x = sp.mappingAt? x ∨
      sp₁.mappingAt? x = (sp.mappingAt? x).map fun m => { m with permissions := a.permissions } :=
    fun x => (Regions.protectPages sp st n a.permissions ok.2 (x / BackingStore.pageSize)).2
  have out₁ : ∀ x, Outside st 1 x → sp₁.mappingAt? x = sp.mappingAt? x := fun x hx =>
    (Regions.protectPages sp st n a.permissions ok.2 (x / BackingStore.pageSize)).1
      (by unfold Outside at hx; omega)
  have ct₁ : (Mprotect.protect k t.space a n).currentTask? = some t := cur
  have sel₁ : (Mprotect.protect k t.space a n).space? t.space = some sp₁ :=
    ProvableZdr.Llama2c.Musl.Mman.modify_space_some found _
  -- the space after
  let sp' := if split then sp₁.splitRange st (Range.pageCount a.length) else sp₁
  have hsp' : Memory.space eff.kernel = sp' ∧ eff.kernel.currentSpace? = some sp' := by
    rw [hk]
    cases split
    · exact space_modify cur found _
    · exact space_modify ct₁ sel₁ _
  have ok' : RegionsOk sp' := by
    dsimp only [sp']; split <;> first | exact ok₁.splitRange _ _ | exact ok₁
  have wp' : Budget.wp sp' ≤ Budget.wp sp + 1 := by
    dsimp only [sp']; split
    · rw [Budget.wp_splitRange _ _ _ ok₁.2]; exact wp₁
    · exact wp₁
  have same' : ∀ x, sp'.mappingAt? x = sp₁.mappingAt? x := by
    intro x; dsimp only [sp']; split
    · exact Regions.splitRange sp₁ _ _ ok₁.2 _
    · rfl
  have pb₁ : sp₁.programBreak = sp.programBreak := by
    dsimp only [sp₁]
    unfold AddressSpace.protectPages AddressSpace.modifyRegions
    dsimp only
    split
    · rfl
    · simp only [AddressSpace.splitAt]
      repeat' split
      all_goals rfl
  have pb' : sp'.programBreak = sp.programBreak := by
    dsimp only [sp']; split
    · unfold AddressSpace.splitRange
      split
      · exact pb₁
      · simp only [AddressSpace.splitAt]
        repeat' split
        all_goals exact pb₁
    · exact pb₁
  refine ⟨sp', hsp'.2, hsp'.1, ok', wp', pb', ?_, fun x => by rw [same' x]; exact rel₁ x,
    fun x hx => (same' x).trans (out₁ x hx), ?_, hval⟩
  · rw [hk]; cases split <;> rfl
  · intro h0 x hx
    obtain ⟨e1, -⟩ := mprotect_success he h0 hl
    rw [h1] at e1
    have hs := (space_modify cur found (·.protectPages st 1 a.permissions)).1
    rw [← hsp'.1, e1]
    change (Memory.space (k.modifySpace t.space (·.protectPages st 1 a.permissions))).mappingAt? x = _
    rw [hs]
    unfold Outside at hx
    change (sp.protectPages st 1 a.permissions).mapping? (x / BackingStore.pageSize) = _
    rw [protectPages_inside sp st 1 a.permissions ok.2 (by omega) (by omega)]
    rfl

end ProvableZdr.Llama2c.Basic.Space
