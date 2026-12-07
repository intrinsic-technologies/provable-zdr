import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationStep
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth

/-! # `OwnRunIsolation`: PID 1's own run keeps `KernelFrame.ParentIsolation`

Used inside the induction (an `InvariantExtra` field): no `Machine.Invariant`,
`Invariant.sourceFacts` or `Row.holds` in this file or its imports.

Why a walk: an instruction step is not a catalog handler and no row states the kernel edits of
an attempt; the walk is over `KernelFrame.RunEdits` (the main proof's own decomposition of the run into
generated passes, write repair, stack growth, syscall entry and group exit). Each edit leaves
space 0 alone, or adds to it only pages at or above the allocation cursor, which no other space
and no file holds. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

/-! ## Transport -/

/-- Space 0 of `u` names only pages of `k`'s space-0 mappings, or pages at or above `k`'s cursor. -/
def Space0Fresh (k u : KernelData) : Prop :=
  ∀ sp', u.space? ⟨0⟩ = some sp' → ∀ a m pb, sp'.mappingAt? a = some m → m.backing = some pb →
    (∃ sp a0 m0, k.space? ⟨0⟩ = some sp ∧ sp.mappingAt? a0 = some m0 ∧ m0.backing = some pb) ∨
    k.backing.nextPage ≤ pb

theorem page_of_mapping {sp : AddressSpace} {a : Nat} {m : AddressSpace.Mapping} {pb : Nat}
    (mapped : sp.mappingAt? a = some m) (back : m.backing = some pb) :
    (sp.pages[a / BackingStore.pageSize]?).bind (·.backing) = some pb := by
  have backing : VM.backingPage sp a = some pb := by simp [VM.backingPage, mapped, back]
  obtain ⟨d, row, found⟩ := VM.backingPage_page backing
  simp [← Std.TreeMap.get?_eq_getElem?, row, found]

/-- The isolation survives a kernel edit that changes no space but 0, keeps the file pages, and
adds to space 0 only fresh pages. -/
theorem isolation_of_fresh {k u : KernelData} (old : ParentIsolation k) (alloc : PageAlloc k)
    (frame : PageFrame k u) (files : u.fileSystem = k.fileSystem)
    (others : ∀ id, id ≠ ⟨0⟩ → u.space? id = k.space? id) (fresh : Space0Fresh k u) :
    ParentIsolation u := by
  intro sp' vm a m pb mapped back
  rcases fresh sp' vm a m pb mapped back with ⟨sp, a0, m0, vm0, mapped0, back0⟩ | high
  · exact (old sp vm0 a0 m0 pb mapped0 back0).of_pageFrame frame
  · refine ⟨⟨fun tid t other found => ?_⟩, ?_, ?_⟩
    · obtain ⟨o, was, same⟩ := frame.tasks tid t found
      obtain ⟨nz, bound⟩ := alloc.peers tid o other was
      refine ⟨same ▸ nz, fun sp2 seen q hit => ?_⟩
      have seen0 : k.space? o.space = some sp2 := by
        rw [same, ← others t.space (same ▸ nz)]; exact seen
      exact Nat.not_le_of_lt (bound sp2 seen0 q pb hit) high
    · exact (alloc.step frame).parent sp' vm _ pb (page_of_mapping mapped back)
    · intro mem
      rw [files] at mem
      exact Nat.not_le_of_lt (alloc.files pb mem) high

/-- One kernel edit keeps the isolation and the page bounds. -/
def Keeps (k u : KernelData) : Prop :=
  ParentIsolation k → PageAlloc k → ParentIsolation u ∧ PageAlloc u

theorem Keeps.trans {a b c : KernelData} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun old alloc => let mid := ab old alloc; bc mid.1 mid.2

theorem Keeps.same {k u : KernelData} (step : PageStep k u)
    (same : u.space? ⟨0⟩ = k.space? ⟨0⟩) : Keeps k u :=
  fun old alloc => ⟨old.of_frame (step alloc) same, alloc.step (step alloc)⟩

theorem Keeps.fresh {k u : KernelData} (step : PageStep k u) (files : u.fileSystem = k.fileSystem)
    (others : ∀ id, id ≠ ⟨0⟩ → u.space? id = k.space? id) (fresh : Space0Fresh k u) : Keeps k u :=
  fun old alloc => ⟨isolation_of_fresh old alloc (step alloc) files others fresh,
    alloc.step (step alloc)⟩

/-! ## The edits of a run -/

/-- A private-file copy puts the page at the cursor in place of one page-table entry. -/
theorem copyFilePage_keeps {k u : KernelData} {slot : AddressSpaceId} {page : Nat}
    (got : k.copyFilePage slot page = some u) : Keeps k u := by
  have step := PageStep.copyFilePage got
  unfold KernelData.copyFilePage at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
  obtain ⟨sp, vm, ⟨copy, store⟩, repaired, rfl⟩ := got
  by_cases zero : slot = ⟨0⟩
  · subst zero
    refine Keeps.fresh step rfl (fun id ne => TwoProcessFrame.modifySpace_peer _ (Ne.symm ne) _) ?_
    unfold AddressSpace.copyFilePage at repaired
    split at repaired <;> try contradiction
    rename_i mapping shownAt
    split at repaired <;> try contradiction
    cases repaired
    intro sp' vm' a m pb mapped back
    have eq : sp' = sp.setPage page (AddressSpace.Page.ofMapping
        { mapping with backing := some k.backing.nextPage, fileState := .copy }) := by
      simp only [KernelData.modifySpace, KernelData.space?, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify_self] at vm' vm
      rw [vm] at vm'
      exact (Option.some.inj vm').symm
    subst eq
    by_cases here : a / BackingStore.pageSize = page
    · right
      have row := page_of_mapping mapped back
      rw [here] at row
      simp only [AddressSpace.setPage, Std.TreeMap.getElem?_modify_self] at row
      cases was : sp.pages[page]? with
      | none => simp [was] at row
      | some d =>
        simp only [was, Option.map_some, Option.bind_some, AddressSpace.Page.ofMapping] at row
        exact Nat.le_of_eq (Option.some.inj row)
    · left
      have kept : (sp.setPage page (AddressSpace.Page.ofMapping
          { mapping with backing := some k.backing.nextPage, fileState := .copy })).mappingAt? a =
          sp.mappingAt? a := by
        simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
          AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
        rw [if_neg (by simpa using Ne.symm here)]
      exact ⟨sp, a, m, vm, kept ▸ mapped, back⟩
  · exact Keeps.same step (TwoProcessFrame.modifySpace_peer _ zero _)

theorem repair_keeps {k u : KernelData} {tid : Tid} {trap : Trap}
    (repair : Attempt.repairWrite? k tid trap = some u) : Keeps k u := by
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at repair
  obtain ⟨_, _, task, _, mapping, _, _, _, copied, got, eq⟩ := repair
  cases eq
  exact (copyFilePage_keeps got).trans (Keeps.same (PageStep.modifyTask _ _ _ (fun _ => rfl)) rfl)

private abbrev AtRegion := privconst% ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
  ProvableZdr.Gate.Proof.Extra.KernelStop.CopyGrowth.AtRegion
private abbrev regionsOutside := @(privconst% ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
  ProvableZdr.Gate.Proof.Extra.KernelStop.CopyGrowth.regionsOutside)
private abbrev afterGrow := privconst% ProvableZdr.Gate.Proof.CrossTaskRetryGrowth
  ProvableZdr.Gate.Proof.PageStep.afterGrow

/-- A backed mapping of space 0 after a growth of space 0 is the mapping before it, or names a
page at or above the old cursor. Adapted from `Extra.KernelStop.CopyGrowth.missing_backing_origin`
(which covers mappings with no backing). -/
theorem grow_origin {k : KernelData} {start n : Nat} {stack : AddressSpace.Mapping} {addr : Nat}
    {m : AddressSpace.Mapping} {pb : Nat}
    (upper : k.mappingAt? ⟨0⟩ ((start+n)*BackingStore.pageSize) = some stack)
    (mapped : (StackGrowth.grow k ⟨0⟩ start n stack.permissions stack.kind).mappingAt? ⟨0⟩ addr = some m)
    (back : m.backing = some pb) : k.mappingAt? ⟨0⟩ addr = some m ∨ k.backing.nextPage ≤ pb := by
  obtain ⟨sp,atSp,atUpper⟩ := Option.bind_eq_some_iff.mp upper
  obtain ⟨grown,atG,hit⟩ := Option.bind_eq_some_iff.mp mapped
  by_cases zero : n = 0
  · subst n
    simp only [StackGrowth.grow,beq_self_eq_true,ite_true] at atG
    cases Option.some.inj (atG.symm.trans atSp)
    left
    simpa only [KernelData.mappingAt?,atSp,Option.bind_some] using hit
  let q := addr / BackingStore.pageSize
  obtain ⟨data,dataG,reg,used,view⟩ := (show ∃ data, grown.pages[q]? = some data ∧
      ∃ reg, grown.region? q = some reg ∧ reg.2.mapping (q-reg.1) data = m from by
    obtain ⟨data,row,selected⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨reg,seen,eq⟩ := Option.bind_eq_some_iff.mp selected
    exact ⟨data,row,reg,seen,Option.some.inj eq⟩)
  have dataBack : data.backing = some pb := by rw [← view] at back; exact back
  obtain ⟨_,atOther,pages⟩ := VM.stackGrowth_pages k ⟨0⟩ sp atSp start n stack.permissions stack.kind
  cases Option.some.inj (atOther.symm.trans atG)
  rw [pages] at dataG
  unfold AddressSpace.mapPages at dataG
  rw [VM.mapRegion_pages _ _ _ _ zero] at dataG
  split at dataG
  · cases dataG
    right
    simp only [Option.some.injEq] at dataBack
    rw [← dataBack]
    exact Nat.le_add_right _ _
  · rename_i away
    left
    change ¬(start ≤ q ∧ q < start+n) at away
    let mappedSpace := sp.mapPages start k.backing.nextPage n stack.permissions stack.kind true
    have result : grown = afterGrow mappedSpace start n := by
      change k.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp at atSp
      simp only [StackGrowth.grow,beq_iff_eq,zero,ite_false,KernelData.space?,KernelData.mapFreshPages,
        KernelData.allocateZeroed,KernelData.allocate,BackingStore.allocate,KernelData.modifySpace,
        Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_modify_self,atSp,Option.map_some] at atG
      exact (Option.some.inj atG).symm
    have bound : sp.mapping? (start+n) = some stack := by
      simpa only [AddressSpace.mappingAt?,Nat.mul_div_cancel _ (by decide : 0 < BackingStore.pageSize)] using atUpper
    have observed : AtRegion grown q data m := ⟨reg.1,reg.2,used,view⟩
    rw [result] at observed
    obtain ⟨f,r,old,eq⟩ := regionsOutside sp start n k.backing.nextPage stack.permissions stack.kind bound
      (Nat.pos_of_ne_zero zero) (p := q) (by omega) observed
    simp only [KernelData.mappingAt?,atSp,Option.bind_some,AddressSpace.mappingAt?,AddressSpace.mapping?,Std.TreeMap.get?_eq_getElem?]
    change (do let d ← sp.pages[q]?; let (j,v) ← sp.region? q; pure (v.mapping (q-j) d)) = some m
    simp [dataG,old,eq]

theorem growth_keeps {k u : KernelData} {tid : Tid} {trap : Trap} {fails : Bool}
    (growth : Attempt.growStack? k tid trap fails = some u) : Keeps k u := by
  have step := PageStep.growStack parentGrowth growth
  unfold Attempt.growStack? at growth
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at growth
  obtain ⟨_, _, task, live, outcome⟩ := growth
  split at outcome <;> try contradiction
  rename_i start count perm kind grows
  cases outcome
  obtain ⟨stack, upper, rfl, rfl⟩ := growth_source grows
  have away : ∀ id, task.space ≠ id →
      (StackGrowth.grow k task.space start count stack.permissions stack.kind).space? id = k.space? id := by
    intro id other
    unfold StackGrowth.grow
    split
    · rfl
    · rw [TwoProcessFrame.modifySpace_peer _ other _]
      exact TwoProcessFrame.modifySpace_peer _ other _
  by_cases zero : task.space = ⟨0⟩
  · refine Keeps.fresh step ?_ (fun id ne => away id (by rw [zero]; exact Ne.symm ne)) ?_
    · change (StackGrowth.grow k task.space start count stack.permissions stack.kind).fileSystem = _
      unfold StackGrowth.grow; split <;> rfl
    · intro sp' vm a m pb mapped back
      change (StackGrowth.grow k task.space start count stack.permissions stack.kind).space? ⟨0⟩ =
        some sp' at vm
      rw [zero] at vm upper
      have at0 : (StackGrowth.grow k ⟨0⟩ start count stack.permissions stack.kind).mappingAt? ⟨0⟩ a =
          some m := by simp only [KernelData.mappingAt?, vm, Option.bind_some, mapped]
      rcases grow_origin upper at0 back with old | high
      · obtain ⟨sp, vm0, mapped0⟩ := Option.bind_eq_some_iff.mp old
        exact .inl ⟨sp, a, m, vm0, mapped0, back⟩
      · exact .inr high
  · exact Keeps.same step (away ⟨0⟩ zero)

private abbrev startExitOrigin := @(privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)

/-- Every edit of a run keeps the isolation and the page bounds. -/
theorem runEdits_keeps {k u : KernelData} (edits : RunEdits k u) : Keeps k u := by
  induction edits with
  | generated frame =>
    obtain ⟨b, edit⟩ := frame.changes
    rcases edit with same | ⟨tid, t, trap, _, found, _, same⟩
    · exact Keeps.same (.of_frame (.of_tables (by rw [same]) (by rw [same])
        (by intro i v seen; rw [same] at seen; exact ⟨v, seen, rfl⟩) frame.cursor)) (by rw [same]; rfl)
    · exact Keeps.same (.of_frame (.of_tables (by rw [same]; rfl) (by rw [same]; rfl) (by
        intro i v seen
        rw [same, task?_setTask] at seen
        split at seen
        · rename_i eq
          subst eq
          cases seen
          exact ⟨t, found, rfl⟩
        · exact ⟨v, seen, rfl⟩) frame.cursor)) (by rw [same]; rfl)
  | repair r => exact repair_keeps r
  | growth g => exact growth_keeps g
  | syscall caller entry =>
    exact Keeps.same (PageStep.setTask _ _ _ (Option.get_mem caller.present) rfl) rfl
  | @groupExit k pid proc signal found child =>
    have kept := Stored.groupExit k pid proc (.killed signal true) (k.threadsInOrder pid)
    have spaces : (VM.startGroupExitMembers k pid proc (.killed signal true)
        (k.threadsInOrder pid)).spaces = k.spaces := by
      have := congrArg KernelData.spaces kept.fields; exact this
    have files : (VM.startGroupExitMembers k pid proc (.killed signal true)
        (k.threadsInOrder pid)).fileSystem = k.fileSystem := by
      have := congrArg KernelData.fileSystem kept.fields; exact this
    have cursor : k.backing.nextPage ≤ (VM.startGroupExitMembers k pid proc (.killed signal true)
        (k.threadsInOrder pid)).backing.nextPage := by
      have := congrArg (fun v => v.backing.nextPage) kept.fields; exact Nat.le_of_eq this.symm
    exact Keeps.same (.of_frame (.of_tables spaces files
      (startExitOrigin (fun _ t h => ⟨t, h, rfl⟩) pid proc _ _) cursor))
      (by change (VM.startGroupExitMembers k pid proc (.killed signal true)
        (k.threadsInOrder pid)).spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces])
  | trans _ _ a b => exact a.trans b

/-! ## The claim -/

/-- `OwnRunIsolation` (`Sub/PhaseWindows/ParentIsolationStep.lean`): PID 1's own
instruction keeps the isolation. -/
theorem ownRunIsolation : Sub.PhaseWindows.OwnRunIsolation := by
  intro h s w i u es inv mi sel iso step
  exact (runEdits_keeps (run_edits mi step) iso mi.peerPages.2).1

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
