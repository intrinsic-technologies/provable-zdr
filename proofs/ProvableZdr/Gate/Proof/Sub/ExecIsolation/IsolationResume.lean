import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationRun
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

/-! # `ResumeIsolation`: a resume keeps `KernelFrame.ParentIsolation`

Used inside the induction (an `InvariantExtra` field): no `Machine.Invariant`,
`Invariant.sourceFacts` or `Row.holds` in this file or its imports.

Why a walk: a resume retries a blocked kernel wait; it is kernel code, not a catalog handler,
and no row states its edits. `KernelFrame.ResumeFrame` carries `peerPages`, which speaks only
of the writable private parent mappings, so it does not give the isolation of every backed
space-0 page. No new walk is written here: we instantiate the generic retry walk
`Sub.KfFields.RetryWalk.preserve` (main proof), which reduces a resume to seven primitive edits:
table rewrites, a task replacement, user stores, a queued signal, a group exit, a reap and a
retry stack growth. Each edit keeps space 0, or adds to it only pages at or above the cursor
(`IsolationRun`'s `Keeps.same` / `Keeps.fresh`). -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame

/-- The isolation, with the page bounds that carry it. -/
def Isolated (k : KernelData) : Prop := ParentIsolation k ∧ PageAlloc k

theorem Keeps.apply {k u : KernelData} (keeps : Keeps k u) (h : Isolated k) : Isolated u :=
  keeps h.1 h.2

/-- Copy faults and byte stores of a user copy. -/
theorem storeEdits_keeps {k u : KernelData} (edits : StoreEdits k u) : Keeps k u := by
  induction edits with
  | refl k => exact fun old alloc => ⟨old, alloc⟩
  | page copied => exact copyFilePage_keeps copied
  | backing _ written =>
    exact Keeps.same (.of_frame (.of_tables rfl rfl (fun _ t row => ⟨t, row, rfl⟩)
      (Nat.le_of_eq (VM.writeBytes_nextPage written).symm))) rfl
  | trans _ _ a b => exact a.trans b

/-- A retry stack growth of any space. -/
theorem retryGrow_keeps {k : KernelData} {id : AddressSpaceId} {start n : Nat}
    {stack : AddressSpace.Mapping}
    (upper : k.mappingAt? id ((start+n)*BackingStore.pageSize) = some stack) :
    Keeps k (StackGrowth.grow k id start n stack.permissions stack.kind) := by
  have step := PageStep.retryGrowth upper
  have away : ∀ other, id ≠ other →
      (StackGrowth.grow k id start n stack.permissions stack.kind).space? other = k.space? other := by
    intro other ne
    unfold StackGrowth.grow
    split
    · rfl
    · rw [TwoProcessFrame.modifySpace_peer _ ne _]
      exact TwoProcessFrame.modifySpace_peer _ ne _
  by_cases zero : id = ⟨0⟩
  · subst zero
    refine Keeps.fresh step ?_ (fun other ne => away other (Ne.symm ne)) ?_
    · unfold StackGrowth.grow; split <;> rfl
    · intro sp' vm a m pb mapped back
      have at0 : (StackGrowth.grow k ⟨0⟩ start n stack.permissions stack.kind).mappingAt? ⟨0⟩ a =
          some m := by simp only [KernelData.mappingAt?, vm, Option.bind_some, mapped]
      rcases grow_origin upper at0 back with old | high
      · obtain ⟨sp, vm0, mapped0⟩ := Option.bind_eq_some_iff.mp old
        exact .inl ⟨sp, a, m, vm0, mapped0, back⟩
      · exact .inr high
  · exact Keeps.same step (away ⟨0⟩ zero)

private abbrev startExitOrigin' := @(privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)

/-- A group exit marks tasks and processes; spaces, files and the store stay. -/
theorem groupExit_keeps (k : KernelData) (pid proc status members) :
    Keeps k (VM.startGroupExitMembers k pid proc status members) := by
  have kept := Stored.groupExit k pid proc status members
  have spaces : (VM.startGroupExitMembers k pid proc status members).spaces = k.spaces := by
    have := congrArg KernelData.spaces kept.fields; exact this
  have files : (VM.startGroupExitMembers k pid proc status members).fileSystem = k.fileSystem := by
    have := congrArg KernelData.fileSystem kept.fields; exact this
  have cursor : k.backing.nextPage ≤ (VM.startGroupExitMembers k pid proc status members).backing.nextPage := by
    have := congrArg (fun v => v.backing.nextPage) kept.fields; exact Nat.le_of_eq this.symm
  exact Keeps.same (.of_frame (.of_tables spaces files
    (startExitOrigin' (fun _ t h => ⟨t, h, rfl⟩) pid proc _ _) cursor))
    (by change (VM.startGroupExitMembers k pid proc status members).spaces.get? ⟨0⟩ =
          k.spaces.get? ⟨0⟩; rw [spaces])

/-- A reap removes the child's rows and charges the parent. -/
theorem reap_keeps (k : KernelData) (pid parent : ProcessId) (total : ResourceUsage) :
    Keeps k ((k.reapProcess pid).modifyProcess parent
      fun p => {p with reapedUsage := p.reapedUsage.add total}) := by
  have origins : TaskSpaceOrigins k (k.reapProcess pid) := by
    intro i t row
    simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at row
    obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
    refine ⟨b, hit, ?_⟩
    repeat' first | rfl | split
  have pf : PageStep k (k.reapProcess pid) := .of_frame (.of_tables rfl rfl origins (Nat.le_refl _))
  exact Keeps.same (pf.trans (PageStep.modifyProcess _ parent _)) rfl

instance isolatedRetry : Sub.KfFields.RetryWalk.Property Isolated where
  tables {k u} h tasks spaces fs backing _ _ :=
    (Keeps.same (.of_frame (.of_tables spaces fs
      (fun _ t hit => ⟨t, by simpa only [KernelData.task?, tasks] using hit, rfl⟩)
      (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)))
      (by change u.spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces])).apply h
  task {k i t a} h hit _ same _ := (Keeps.same (PageStep.setTask _ _ _ hit same.symm) rfl).apply h
  stores h edits := (storeEdits_keeps edits).apply h
  queue id info h := (Keeps.same (PageStep.modifyTask _ id
    (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl)) rfl).apply h
  fatal pid proc status members h := (groupExit_keeps _ pid proc status members).apply h
  reap pid parent total h := (reap_keeps _ pid parent total).apply h
  grow upper h := (retryGrow_keeps upper).apply h

/-! ## The claim -/

/-- `ResumeIsolation` (`Sub/PhaseWindows/ParentIsolationStep.lean`): a resume keeps
the isolation. -/
theorem resumeIsolation : Sub.PhaseWindows.ResumeIsolation := by
  intro h s w tid answers u es inv mi iso step
  exact (Sub.KfFields.RetryWalk.preserve (F := Isolated) mi ⟨iso, mi.peerPages.2⟩ step).1

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
