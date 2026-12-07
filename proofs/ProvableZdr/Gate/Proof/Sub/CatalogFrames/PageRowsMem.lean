import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsTask
import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerMappings

/-! # Page rows: the mapping rows 10, 11, 12

A child's mprotect, munmap and brk edit only the caller's space, which is not space 0
(`PageAlloc.peers`). Splits, protections, unmaps and a program-break move keep or drop page-table
entries (`PagesWithin`); a brk growth maps pages at the cursor.

Why a walk for brk: `Procs.break_body_at`'s hook is an arbitrary edit `modifySpace t.space f`,
and an arbitrary edit can put a parent page into the child's space; CrossTask's `brkKeeps` is
private and quantifies over every slot, space 0 included. `breakIso` below is
`Procs.break_body_at` with one hook per edit that brk makes (split, unmap, fresh pages, break).
mprotect and munmap need no walk: `mprotect_result_at` and `munmap_result_at` state the effect.
Why not a catalog frame: no catalog frame states the spaces, the backing store or the task spaces
(`PageRows.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Sub.ExecIsolation.IsolationProof

/-- Adapted from `Machine/ParentBss.lean:1422-1435`. -/
private theorem space_modify {k : KernelData} {slot id : AddressSpaceId}
    {f : AddressSpace → AddressSpace} {sp' : AddressSpace}
    (found : (k.modifySpace slot f).space? id = some sp') :
    (slot = id ∧ ∃ sp, k.space? id = some sp ∧ sp' = f sp) ∨ (slot ≠ id ∧ k.space? id = some sp') := by
  change (k.spaces.modify slot f)[id]? = some sp' at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i equal
    have eq : slot = id := by simpa using equal
    subst eq
    obtain ⟨prior, hp, rfl⟩ := Option.map_eq_some_iff.mp found
    exact .inl ⟨rfl, prior, hp, rfl⟩
  · rename_i differs
    exact .inr ⟨fun eq => differs (by simp [eq]), found⟩

/-- Every backed page-table entry of `f sp` is one of `sp`. -/
def PagesWithin (f : AddressSpace → AddressSpace) : Prop :=
  ∀ (sp : AddressSpace) (q p : Nat), ((f sp).pages[q]?).bind (·.backing) = some p →
    ∃ q' : Nat, (sp.pages[q']?).bind (·.backing) = some p

/-- An edit of a space other than 0 that adds no page-table entry. -/
theorem IsoFree.modifyPeer {k : KernelData} {id : AddressSpaceId} (h : IsoFree k)
    (peer : id ≠ ⟨0⟩) {f : AddressSpace → AddressSpace} (within : PagesWithin f) :
    IsoFree (k.modifySpace id f) := by
  have hsp0 : (k.modifySpace id f).space? ⟨0⟩ = k.space? ⟨0⟩ :=
    TwoProcessFrame.modifySpace_peer k peer _
  refine ⟨(Keeps.same (k := k) (u := k.modifySpace id f) (.of_frame ⟨Nat.le_refl _,
    fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩) hsp0).apply h.1, ⟨h.2.files, h.2.vms⟩⟩
  · intro sid sp' found q p hit
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · obtain ⟨q', hit'⟩ := within sp q p hit
      exact .inl ⟨sp, q', hsp, hit'⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

/-- Adapted from `Machine/ParentBss.lean:1513-1516`. -/
theorem within_splitRange (start count : Nat) : PagesWithin (·.splitRange start count) := by
  unfold PagesWithin
  intro sp q p hit
  have hp : (sp.splitRange start count).pages = sp.pages := by
    unfold AddressSpace.splitRange AddressSpace.splitAt
    repeat' first | rfl | split
  rw [hp] at hit
  exact ⟨q, hit⟩

/-- Adapted from `Machine/ParentBss.lean:1535-1539`. -/
theorem within_protectPages (start count : Nat) (perm : AddressSpace.Permissions) :
    PagesWithin (·.protectPages start count perm) := by
  unfold PagesWithin
  intro sp q p hit
  have hp : (sp.protectPages start count perm).pages = sp.pages := by
    unfold AddressSpace.protectPages AddressSpace.modifyRegions AddressSpace.splitAt
    dsimp only
    repeat' first | rfl | split
  rw [hp] at hit
  exact ⟨q, hit⟩

/-- Adapted from `Machine/ParentBss.lean:1487-1497`. -/
theorem within_unmapPages (start count : Nat) : PagesWithin (·.unmapPages start count) := by
  unfold PagesWithin
  intro sp q p hit
  by_cases hzero : count = 0
  · simp [AddressSpace.unmapPages, hzero] at hit
    exact ⟨q, hit⟩
  · simp only [AddressSpace.unmapPages, beq_iff_eq, hzero, ite_false,
      Std.TreeMap.getElem?_filter'] at hit
    cases hq : sp.pages[q]? with
    | none => simp [hq] at hit
    | some d =>
      simp only [hq, Option.filter_some] at hit
      split at hit <;> try simp at hit
      exact ⟨q, by rw [hq]; exact hit⟩

theorem within_programBreak (brk : AddressSpace.ProgramBreak) :
    PagesWithin fun sp => {sp with programBreak := brk} := by
  unfold PagesWithin
  exact fun _ q _ hit => ⟨q, hit⟩

/-- A growth of a space other than 0 by pages at the cursor. Adapted from
`Machine/ParentBss.lean:1556-1600`. -/
theorem IsoFree.freshPeer {k : KernelData} {id : AddressSpaceId} (h : IsoFree k)
    (peer : id ≠ ⟨0⟩) (start count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind) (down : Bool) :
    IsoFree (k.mapFreshPages id start count perm kind down) := by
  have hsp0 : (k.mapFreshPages id start count perm kind down).space? ⟨0⟩ = k.space? ⟨0⟩ := by
    unfold KernelData.mapFreshPages
    exact TwoProcessFrame.modifySpace_peer _ peer _
  have hnext : (k.mapFreshPages id start count perm kind down).backing.nextPage =
      k.backing.nextPage + count := by
    unfold KernelData.mapFreshPages KernelData.allocateZeroed KernelData.allocate
      BackingStore.allocate KernelData.modifySpace
    rfl
  refine ⟨(Keeps.same (k := k) (u := k.mapFreshPages id start count perm kind down)
    (.of_frame ⟨by rw [hnext]; exact Nat.le_add_right _ _,
    fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩) hsp0).apply h.1,
    ⟨h.2.files, h.2.vms⟩⟩
  · intro sid sp' found q p hit
    unfold KernelData.mapFreshPages at found
    rcases space_modify found with ⟨rfl, sp, hsp, rfl⟩ | ⟨_, hsp⟩
    · by_cases hzero : count = 0
      · subst hzero
        simp [AddressSpace.mapPages, AddressSpace.mapRegion] at hit
        exact .inl ⟨sp, q, hsp, hit⟩
      · unfold AddressSpace.mapPages at hit
        rw [VM.mapRegion_pages _ _ _ _ hzero] at hit
        split at hit
        · rename_i inside
          have fresh : k.backing.nextPage + (q - start) = p := Option.some.inj hit
          have width : q - start < count := by
            have := inside.2; change q < start + count at this; omega
          exact .inr (.inr ⟨by rw [← fresh]; exact Nat.le_add_right _ _,
            by rw [← fresh, hnext]; exact Nat.add_lt_add_left width _⟩)
        · exact .inl ⟨sp, q, hsp, hit⟩
    · exact .inl ⟨sp', q, hsp, hit⟩
  · intro addr pb page
    exact .inl ⟨addr, page.of_parent_space hsp0.symm⟩

/-- mprotect's effect on a space other than 0. -/
theorem protectIso {k : KernelData} {sid : AddressSpaceId} (old : IsoFree k) (off : sid ≠ ⟨0⟩)
    (sp args choice) : IsoFree (Memory.Mprotect.effect k sid sp args choice).kernel := by
  unfold Memory.Mprotect.effect Memory.Mprotect.protect
  repeat' first
    | exact old
    | exact old.modifyPeer off (within_protectPages _ _ _)
    | exact (old.modifyPeer off (within_protectPages _ _ _)).modifyPeer off (within_splitRange _ _)
    | split

/-- munmap's effect on a space other than 0. -/
theorem unmapIso {k : KernelData} {sid : AddressSpaceId} {sp} (old : IsoFree k) (off : sid ≠ ⟨0⟩)
    (args) (choice : Memory.Munmap.Choice sp args) :
    IsoFree (Memory.Munmap.effect k sid args choice).kernel := by
  cases choice <;> cases valid : Memory.Munmap.valid args <;>
    simp only [Memory.Munmap.effect, valid, Bool.false_eq_true, ite_false, ite_true,
      Effect.returning] <;>
    first
      | exact old
      | exact old.modifyPeer off (within_splitRange _ _)
      | exact old.modifyPeer off (within_unmapPages _ _)

open Files.WriteActions.KernelKeeps in
/-- Adapted from `Machine/ProcessMappings.lean:31-40`. -/
local macro "mapping_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Procs.action_read Walk.Reads.space
  | with_reducible exact task
  | with_reducible exact process
  | with_reducible exact answer
  | with_reducible apply ret
  | with_reducible apply stop
  | with_reducible apply branch
  | with_reducible refine seq ?_ (fun _ => ?_)
  | split)

/-- Adapted from `Machine/ProcessMappings.lean` (`brk_choice`): on lean-x86 the data-limit
refusal is a pure `dataRefusal` and the reply's answer is `Brk.Choice.read`. -/
private theorem brk_choice (unresolved crosses) : Walk.Reads (Memory.Brk.Choice.read unresolved crosses) := by
  unfold Memory.Brk.Choice.read
  repeat' reads_step

open Files.WriteActions.KernelKeeps in
set_option maxHeartbeats 2000000 in
/-- The brk handler of a task whose space is not 0. Adapted from
`Machine/ProcessMappings.lean:67-85` (`Procs.break_body_at`), with one hook per space edit. -/
theorem breakIso {c last : Context} {args v} (old : IsoFree c.kernel)
    (peer : ∀ t, c.kernel.currentTask? = some t → t.space ≠ ⟨0⟩)
    (ran : (Memory.Brk.execute args).run c = .ok (v, last)) : IsoFree last.kernel := by
  unfold Memory.Brk.execute at ran
  obtain ⟨t, mid, first, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getCurrentTask first
  have off := peer t found
  have update (f : KernelData → KernelData) (keep : ∀ k, IsoFree k → IsoFree (f k)) :
      Files.WriteActions.KernelKeeps IsoFree (modifyKernel f) := by
    rintro _ _ _ h ⟨⟩; exact keep _ h
  suffices keep : Files.WriteActions.KernelKeeps IsoFree _ from keep old rest
  repeat' first
    | (apply update; intro k h; first
        | exact h.modifyPeer off (within_splitRange _ _)
        | exact h.modifyPeer off (within_unmapPages _ _)
        | exact h.modifyPeer off (within_programBreak _)
        | exact h.freshPeer off _ _ _ _ _)
    | with_reducible exact Procs.action_read (brk_choice ..)
    | with_reducible exact getState
    | mapping_step

/-- **Rows 10, 11, 12.** -/
theorem mappingRows : RowIso [10, 11, 12] := by
  intro h s w answers tid r call inv mi pk child pending member ran start
  have old : IsoFree s.external := ⟨start, mi.pid1.noKvm⟩
  suffices frame : IsoFree r.kernel from frame.1
  have peer (t : Task) (found : s.external.currentTask? = some t) : t.space ≠ ⟨0⟩ :=
    (mi.peerPages.2.peers tid t child (by
      simpa only [KernelData.currentTask?, call.selected, Option.bind_some] using found)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 10 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : IsoFree _ => v.2)
      (handler := Handler.returning fun raw => Memory.Mprotect.execute (.decode raw)) rfl _ ran
    intro last out ran
    obtain ⟨_, inner, _⟩ := Walk.returning_run ran
    exact mprotect_result_at (fun t sp ch found => protectIso old (peer t found) sp _ ch) inner
  · rw [show Engine.syscallNumber call.entry.context = 11 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : IsoFree _ => v.2)
      (handler := Handler.returning fun raw => Memory.Munmap.execute (.decode raw)) rfl _ ran
    intro last out ran
    obtain ⟨_, inner, _⟩ := Walk.returning_run ran
    exact munmap_result_at (fun t sp ch found => unmapIso old (peer t found) _ ch) inner
  · rw [show Engine.syscallNumber call.entry.context = 12 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : IsoFree _ => v.2)
      (handler := Handler.returning fun raw => Memory.Brk.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    exact breakIso old peer inner

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
