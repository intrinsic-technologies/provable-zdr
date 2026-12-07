import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ExitBytes
import ProvableZdr.Gate.Proof.Machine.ProcessExitCleanup
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth

/-! # Page rows: the exit stages

`ExitIso`: each stage of a child's exit keeps the isolation and the page bounds.

* cleanup: the stack retries (`stack_retries_with`, growth target from `exitAdvance_peer`), then
  `Procs.exit_cleanup_stores`: user stores, the exit-work mark and the cleared selection;
* release: `exit_release_raw`, then the release of the departed task's resources. The surviving
  spaces are original spaces (`release_spaces`); the cursor is kept by a fold over
  the public `release_fold` with the rules `cursorRules` below (no walk of the release itself);
* notify: `Procs.exit_notify_exact` and `finish_choices`: the retirement (`Retirement`), a process
  mark, and possibly a reap.

No new walk: the stages are stated by the lemmas above. Why not a catalog frame: an exit stage is
not a catalog handler, and no catalog frame states the spaces, the backing store or the task
spaces (`PageRows.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Sub.ExecIsolation.IsolationProof

/-- A step whose space 0, if present, was space 0 before. -/
theorem keeps_of_origin {k u : KernelData} (step : PageStep k u)
    (origin : ∀ sp, u.space? ⟨0⟩ = some sp → k.space? ⟨0⟩ = some sp) : Keeps k u :=
  fun old alloc => ⟨fun sp vm a m pb mapped back =>
    (old sp (origin sp vm) a m pb mapped back).of_pageFrame (step alloc), alloc.step (step alloc)⟩

/-- The release fold keeps the cursor. -/
def CursorKept (k v : KernelData) : Prop :=
  k.backing.nextPage ≤ v.backing.nextPage ∧ VM.NoKvm v ∧ OnlyVsockSockets v

/-- Adapted from `Machine/KernelFrame/Teardown.lean:142-169` (`spaceRules`), for the cursor. -/
theorem cursorRules (k : KernelData) : ReleaseRules k (CursorKept k) := by
  constructor
  · intro g h id f
    exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩
  · intro g h time last eq
    rcases eq with rfl | rfl
    · exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩
    · exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩
  · rintro g fd h ⟨next, events⟩ one
    have v := release_checked_storage h.2.1 h.2.2 one
    refine ⟨?_, v.free, v.sockets⟩
    show k.backing.nextPage ≤ next.backing.nextPage
    rw [v.backing]; exact h.1
  · rintro g fd h ⟨next, events⟩ one
    have v := release_file_storage h.2.1 h.2.2 one
    refine ⟨?_, v.free, v.sockets⟩
    show k.backing.nextPage ≤ next.backing.nextPage
    rw [v.backing]; exact h.1
  · intro g h t sp ft fs _ _ _
    exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩

/-- The release of a departed task's resources. -/
theorem release_keeps {k u : KernelData} {task es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : Keeps k u := by
  have frame := release_spaces free sockets ran
  have cursor := (release_fold (cursorRules k) ⟨Nat.le_refl _, free, sockets⟩ ran).1
  refine keeps_of_origin (.of_frame ⟨cursor,
    fun _ t hit => ⟨t, by simpa only [KernelData.task?, frame.tasks] using hit, rfl⟩,
    fun p mem => .inl (by simpa only [frame.fs] using mem), ?_, ?_⟩) (fun sp vm => frame.origin _ sp vm)
  · intro id sp' found q p page
    exact .inl ⟨sp', q, frame.origin id sp' found, page⟩
  · rintro addr pb ⟨sp, m, vm, rest⟩
    exact .inl ⟨addr, sp, m, frame.origin _ sp vm, rest⟩

/-- The retirement of an exiting task. -/
theorem retire_keeps {k : KernelData} {tid : Tid} {pid : ProcessId}
    (r : Procs.Retirement k (VM.retireExitTask k tid pid) tid) : Keeps k (VM.retireExitTask k tid pid) := by
  have tables := r.rest
  simp only [Procs.restView, Prod.mk.injEq] at tables
  obtain ⟨spaces, store, _⟩ := retire_storage k tid pid
  have origins : TaskSpaceOrigins k (VM.retireExitTask k tid pid) := by
    intro i t hit
    rw [r.task] at hit
    split at hit
    · contradiction
    · exact ⟨t, hit, rfl⟩
  exact Keeps.same (.of_frame (.of_tables spaces tables.2.2.2.1 origins
    (Nat.le_of_eq (congrArg BackingStore.nextPage store).symm)))
    (by change (VM.retireExitTask k tid pid).spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces])

/-- A reap. Adapted from `Sub/ExecIsolation/IsolationResume.lean:82-93` (`reap_keeps`), without the
parent's charge. -/
theorem reapOnly_keeps (k : KernelData) (pid : ProcessId) : Keeps k (k.reapProcess pid) := by
  have origins : TaskSpaceOrigins k (k.reapProcess pid) := by
    intro i t row
    simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_map] at row
    obtain ⟨b, hit, rfl⟩ := Option.map_eq_some_iff.mp row
    refine ⟨b, hit, ?_⟩
    repeat' first | rfl | split
  exact Keeps.same (.of_frame (.of_tables rfl rfl origins (Nat.le_refl _))) rfl

/-- **`ExitIso`.** -/
theorem exitIso : ExitIso := by
  intro h s w answers tid task work r inv mi pk current child found phase ran start
  obtain ⟨_, facts⟩ := mi.procs
  have other : task.process ≠ .namespaceInit := fun eq =>
    child (congrArg ProcessId.leaderTid ((facts.leaders tid task found).symm.trans eq))
  by_cases cl : work.stage = .cleanup
  · obtain ⟨last, body, kernel⟩ := Walk.runOutcome_ok ran
    rw [kernel]
    unfold Syscalls.advanceExit at body
    apply stack_retries_with
      (S := fun k => PrefixData k ∧ Isolated k ∧ k.current = some tid ∧ k.task? tid = some task)
      (Q := fun _ k => Isolated k) ⟨pk, start, current, found⟩ _ _ body
    · rintro c id first count rem stack ⟨pre, iso, cur, row⟩ failed boundary
      have target := (((privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
        ProvableZdr.Gate.Proof.PrefixExitExec.exitAdvance_peer) (P := fun _ => True) pre cur row child
        other).2 failed).1
      have qG := Quiet.grow c.kernel ⟨id⟩ first count stack.permissions stack.kind
      exact ⟨prefix_at_growth pre target boundary, (retryGrow_keeps boundary).apply iso,
        qG.current.trans cur, by simpa only [KernelData.task?, qG.tasks] using row⟩
    · rintro c next val ⟨pre, iso, cur, row⟩ accepted
      obtain ⟨_, m, nxt, stores, eq⟩ := Procs.exit_cleanup_stores pre.waits cur row cl accepted
      rw [eq]
      exact (((storeEdits_keeps stores).trans
        (Keeps.same (PageStep.modifyTask m tid (fun t => {t with phase := .exiting nxt})
          (fun _ => rfl)) rfl)).trans
        (Keeps.same (PageStep.current _ none) rfl)).apply iso
  · obtain ⟨last, raw, kernel⟩ := PrefixExitExec.final_stage_raw pk current found child other cl ran
    rw [kernel]
    cases st : work.stage with
    | cleanup => exact (cl st).elim
    | release =>
      obtain ⟨_, events, release⟩ := exit_release_raw current found st raw
      have marked : Keeps s.external {s.external.modifyTask tid
          (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none} :=
        (Keeps.same (PageStep.modifyTask _ tid
          (fun t => {t with phase := .exiting {work with stage := .notify}}) (fun _ => rfl)) rfl).trans
          (Keeps.same (PageStep.current _ none) rfl)
      exact (marked.trans (release_keeps ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩ mi.sockets
        release)).apply start
    | notify =>
      obtain ⟨_, status, reported, events, retired, finish⟩ :=
        Procs.exit_notify_exact facts child current found st raw
      have choices := retired.finish_choices facts mi.pid1.pid1Process mi.pid1.pid1Quiet
        mi.defaultActions child finish
      have first := (retire_keeps retired).trans (Keeps.same (PageStep.modifyProcess _ tid.toProcessId
        (fun p => {p with groupExit := some status, leaderExitStatus := some reported})) rfl)
      rcases choices with eq | eq <;> rw [eq]
      · exact first.apply start
      · exact (first.trans (reapOnly_keeps _ _)).apply start

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
