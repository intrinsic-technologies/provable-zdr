import ProvableZdr.Mallocng.AllocMeta.Reserve

/-! Kernel page effects shared by malloc and free. -/

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Regs Call AllInjective NumDisjoint ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.Basic.Space (Outside Allocated FilesApart RegionsOk)

theorem splitAt_programBreak (s : AddressSpace) (c : Nat) : (s.splitAt c).programBreak = s.programBreak := by
  simp only [AddressSpace.splitAt]
  repeat' split
  all_goals rfl

theorem splitRange_programBreak (s : AddressSpace) (a n : Nat) :
    (s.splitRange a n).programBreak = s.programBreak := by
  unfold AddressSpace.splitRange; split
  · rfl
  · rw [splitAt_programBreak, splitAt_programBreak]

theorem unmapPages_programBreak (s : AddressSpace) (a n : Nat) :
    (s.unmapPages a n).programBreak = s.programBreak := by
  unfold AddressSpace.unmapPages; split <;> rfl

theorem mapPages_programBreak (s : AddressSpace) (a b n : Nat) (p : AddressSpace.Permissions)
    (k : AddressSpace.BackingKind) (g : Bool) : (s.mapPages a b n p k g).programBreak = s.programBreak := by
  unfold AddressSpace.mapPages AddressSpace.mapRegion; split
  · rfl
  · exact unmapPages_programBreak s _ _

/-- **What an `mmap` effect on the pages `[P, P + C)` leaves.** -/
structure PageEffect (s k' : KernelData) (P C : Nat) : Prop where
  cm : CallMem s k' (fun x => ¬ Outside P C x) []
  space : ∃ sp', k'.currentSpace? = some sp' ∧ RegionsOk sp' ∧
    sp'.programBreak = (Memory.space s).programBreak ∧ spaceDataPages sp' ≤ spaceDataPages (Memory.space s)
  alloc : Allocated k'
  inj : AllInjective k'
  files : FilesApart k'

section Effects

variable {s : KernelData} {t : Task} {sp : AddressSpace} (cur : s.currentTask? = some t)
  (found : s.space? t.space = some sp) (ok : RegionsOk sp) (alloc : Allocated s) (inj : AllInjective s)
  (files : FilesApart s)

include cur found ok alloc inj files

/-- Endpoint splits only: every mapping kept. -/
theorem effect_split (P C : Nat) :
    PageEffect s (s.modifySpace t.space (·.splitRange P C)) P C ∧
      ∀ x, (Memory.space (s.modifySpace t.space (·.splitRange P C))).mappingAt? x =
        (Memory.space s).mappingAt? x := by
  have hsp : s.currentSpace? = some sp := by simp only [KernelData.currentSpace?, cur, Option.bind_some, found]
  have msp : Memory.space s = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have fr := ProvableZdr.Llama2c.Basic.Space.splitRange cur found P C ok.2
  obtain ⟨ms', cs'⟩ := ProvableZdr.Llama2c.Basic.Space.space_modify cur found (·.splitRange P C)
  have maps : ∀ x, (Memory.space (s.modifySpace t.space (·.splitRange P C))).mappingAt? x =
      (Memory.space s).mappingAt? x := fun x => fr.mappings x trivial
  have locs : ∀ x, Memory.location (Memory.space (s.modifySpace t.space (·.splitRange P C))) x =
      Memory.location (Memory.space s) x := fun x => by
    simp only [Memory.location, AddressSpace.resolve, maps x]
  refine ⟨⟨CallMem.of_frame (fr.restrict fun _ _ => trivial) alloc
      ((KernelKept.refl_of_space ⟨sp, hsp⟩).modifySpace cur _ (.of_mappings maps)) [], ⟨_, cs', ok.splitRange P C, ?_, ?_⟩,
    allocated_of_view alloc locs rfl rfl, fun x y hx hy ne cell l1 => by
      rw [locs] at l1 ⊢; exact inj x y hx hy ne cell l1,
    fr.filesApart files⟩, maps⟩
  · rw [msp]; exact splitRange_programBreak sp P C
  · rw [msp]
    exact Nat.le_of_eq (ProvableZdr.Llama2c.Basic.Space.Budget.wp_splitRange sp P C ok.2)

/-- Fresh `PROT_NONE` pages. -/
theorem effect_fresh (P C : Nat) :
    PageEffect s (s.mapFreshPages t.space P C ⟨false, false, false⟩) P C ∧
      ∀ x, ¬ Outside P C x → ∃ mp,
        (Memory.space (s.mapFreshPages t.space P C ⟨false, false, false⟩)).mappingAt? x = some mp ∧
        (∃ q, mp.backing = some q) ∧ mp.kind = .privateAnonymous ∧
        ∀ q off, Memory.location (Memory.space (s.mapFreshPages t.space P C ⟨false, false, false⟩)) x =
          some (q, off) → s.backing.nextPage ≤ q := by
  have hsp : s.currentSpace? = some sp := by simp only [KernelData.currentSpace?, cur, Option.bind_some, found]
  have msp : Memory.space s = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have fr := ProvableZdr.Llama2c.Basic.Space.fresh cur found ok P C ⟨false, false, false⟩
  have post := Musl.InitTls.mapFresh_current cur found P C ⟨false, false, false⟩
  have msm := ProvableZdr.Llama2c.Basic.Space.fresh_space_eq cur found P C ⟨false, false, false⟩
  have csm : (s.mapFreshPages t.space P C ⟨false, false, false⟩).currentSpace? =
      some (sp.mapPages P s.backing.nextPage C ⟨false, false, false⟩ .privateAnonymous false) := by
    obtain ⟨x, hx⟩ : ∃ x, (s.mapFreshPages t.space P C ⟨false, false, false⟩).currentSpace? = some x :=
      ⟨_, post.1⟩
    rw [hx]; congr 1
    have : Memory.space (s.mapFreshPages t.space P C ⟨false, false, false⟩) = x := by
      simp only [Memory.space, hx, Option.getD_some]
    rw [← this, msm]
  refine ⟨⟨CallMem.of_frame (fr.restrict fun x h => Classical.not_not.mp h) alloc
      ((KernelKept.refl_of_space ⟨sp, hsp⟩).mapFreshPages cur found ok P C _) [], ⟨_, csm,
      ⟨LinuxUserProofs.Memory.Regions.mapPages_regions_positive sp P _ C _ _ ok.1 ok.2,
        LinuxUserProofs.Memory.Regions.mapPages_regions_ordered sp P _ C _ _ ok.1 ok.2⟩,
      by rw [msp]; exact mapPages_programBreak _ _ _ _ _ _ _, ?_⟩,
    ProvableZdr.Llama2c.Basic.Space.fresh_allocated cur found ok P C _ alloc,
    ProvableZdr.Llama2c.Basic.Space.fresh_allInjective cur found ok P C _ alloc inj,
    ProvableZdr.Llama2c.Basic.Space.fresh_filesApart cur found ok P C _ alloc files⟩, fun x hx => ?_⟩
  · have w := ProvableZdr.Llama2c.Basic.Space.Budget.wp_mapPages_le sp P s.backing.nextPage C ⟨false, false, false⟩
      .privateAnonymous false
    rw [msp]
    change ProvableZdr.Llama2c.Basic.Space.Budget.wp _ ≤ ProvableZdr.Llama2c.Basic.Space.Budget.wp sp
    have d0 : ProvableZdr.Llama2c.Basic.Space.Budget.dp ({
          pageCount := C
          permissions := ⟨false, false, false⟩
          kind := .privateAnonymous
          growsDown := false } : AddressSpace.Region) = 0 := by
      unfold ProvableZdr.Llama2c.Basic.Space.Budget.dp; simp
    omega
  · refine ⟨_, ProvableZdr.Llama2c.Basic.Space.fresh_mappingAt cur found ok P C _ hx, ⟨_, rfl⟩, rfl, fun q off hl => ?_⟩
    rw [ProvableZdr.Llama2c.Basic.Space.fresh_location cur found ok P C _ hx] at hl
    have h1 := congrArg Prod.fst (Option.some.inj hl)
    simp only at h1
    rw [← h1]; exact Nat.le_add_right _ _

/-- An unmap. -/
theorem effect_unmap (P C : Nat) :
    PageEffect s (s.unmapPages t.space P C) P C ∧
      ∀ x, ¬ Outside P C x → (Memory.space (s.unmapPages t.space P C)).mappingAt? x = none := by
  have hsp : s.currentSpace? = some sp := by simp only [KernelData.currentSpace?, cur, Option.bind_some, found]
  have msp : Memory.space s = sp := by simp only [Memory.space, hsp, Option.getD_some]
  have fr := ProvableZdr.Llama2c.Basic.Space.unmap cur found ok P C
  obtain ⟨ms', cs'⟩ := ProvableZdr.Llama2c.Basic.Space.space_modify cur found (·.unmapPages P C)
  have inside : ∀ x, ¬ Outside P C x → (Memory.space (s.unmapPages t.space P C)).mappingAt? x = none := by
    intro x hx
    obtain ⟨pos, ord⟩ := ok
    unfold Outside at hx
    change (Memory.space (s.modifySpace t.space (·.unmapPages P C))).mappingAt? x = none
    rw [ms', LinuxUserProofs.Memory.Regions.mappingAt?_eq_mappings,
      LinuxUserProofs.Memory.Regions.unmapPages_mapping _ _ _ _ pos ord, ite_eq_right (by omega)]
  have keep : ∀ x cell, Memory.location (Memory.space (s.unmapPages t.space P C)) x = some cell →
      Memory.location (Memory.space s) x = some cell := by
    intro x cell hl
    by_cases hx : Outside P C x
    · rw [fr.location hx] at hl; exact hl
    · simp only [Memory.location, AddressSpace.resolve, inside x hx] at hl; cases hl
  have origins : MappingOrigins s (s.unmapPages t.space P C) := by
    intro x mp mapped _
    by_cases kept : Outside P C x
    · exact ⟨mp, (fr.mappings x kept).symm.trans mapped, rfl⟩
    · rw [inside x kept] at mapped; contradiction
  refine ⟨⟨CallMem.of_frame (fr.restrict fun x h => Classical.not_not.mp h) alloc
      ((KernelKept.refl_of_space ⟨sp, hsp⟩).modifySpace cur _ origins) [], ⟨_, cs',
      ⟨LinuxUserProofs.Memory.Regions.unmapPages_regions_positive sp P C ok.1 ok.2,
        LinuxUserProofs.Memory.Regions.unmapPages_regions_ordered sp P C ok.1 ok.2⟩, ?_, ?_⟩,
    ⟨fun p hp => alloc.files p hp, fun x p off hl => alloc.mapped x p off (keep x _ hl)⟩,
    fun x y hx hy ne cell l1 l2 => inj x y hx hy ne cell (keep x _ l1) (keep y _ l2),
    ProvableZdr.Llama2c.Basic.Space.unmap_filesApart cur found ok P C files⟩, inside⟩
  · rw [msp]; exact unmapPages_programBreak sp P C
  · rw [msp]; exact ProvableZdr.Llama2c.Basic.Space.Budget.wp_unmapPages_le sp P C

end Effects

/-- Writability through a call that keeps the mappings of the range and of the code. -/
theorem writable_through {code : CodeMap} {z z' : KernelData} {Chg : Nat → Prop}
    {W : List ProvableZdr.Llama2c.Range} (cm : CallMem z z' Chg W) {a : BitVec 64} {n : Nat}
    (hw : Writable code z a n) (hr : ∀ i < n, ¬ Chg (a.toNat + i)) (hc : ∀ x ∈ code, ¬ Chg x.1.toNat) :
    Writable code z' a n := by
  have loc : ∀ x, ¬ Chg x → Memory.location (Memory.space z') x = Memory.location (Memory.space z) x :=
    fun x hx => by simp only [Memory.location, AddressSpace.resolve, cm.maps x hx]
  refine ⟨hw.1, fun i hi => by rw [cm.maps _ (hr i hi)]; exact hw.2.1 i hi, fun x hx i hi j hj cell l1 l2 => ?_⟩
  have i0 : i = 0 := by omega
  subst i0
  have ex : (x.1 + BitVec.ofNat 64 0).toNat = x.1.toNat := by simp
  rw [ex, loc _ (hc x hx)] at l1
  have ej : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := toNat_add_ofNat hw.1 hj
  rw [ej, loc _ (hr j hj), ← ej] at l2
  exact hw.2.2 x hx 0 hi j hj cell (by rw [ex]; exact l1) l2

end ProvableZdr.Mallocng.AM
