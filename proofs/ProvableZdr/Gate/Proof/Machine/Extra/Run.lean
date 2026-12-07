import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.MachineProcsRun

/-! Debug latches of the current CPU and all saved contexts across an instruction,
including fault repairs and fatal traps. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

private theorem classifiedDebug {tid s u}
    (accepted : Attempt.classify tid s = .completed u ∨ Attempt.classify tid s = .syscall u) :
    Machine.debugPending u = false := by
  unfold Attempt.classify at accepted
  repeat' first | split at accepted | rcases accepted with h | h
  all_goals cases h <;> simp_all

/-- Both accepted instruction classifications check debug latches, including after
a write-fault or growth restart. A trap uses a different classification. -/
theorem attemptDebugClear {s tid u inputs} (owner : KernelData.UserExecution s.external tid)
    (outcome : Attempt.run P s owner inputs = .completed u ∨ Attempt.run P s owner inputs = .syscall u) :
    Machine.debugPending u = false := by
  have restarting (fuel state bits fail) (result :
      Attempt.runRestarting P tid inputs.tsc inputs.pageFaultPresent fail (fun _ _ => {}) fuel bits state = .completed u ∨
      Attempt.runRestarting P tid inputs.tsc inputs.pageFaultPresent fail (fun _ _ => {}) fuel bits state = .syscall u) :
      Machine.debugPending u = false := by
    induction fuel generalizing state bits fail with
    | zero => simp [Attempt.runRestarting] at result
    | succ n ih =>
      rw [Attempt.runRestarting] at result
      split at result <;> try solve | rcases result with h|h <;> cases h
      split at result <;> try solve | rcases result with h|h <;> cases h
      rename_i after _
      cases cls : Attempt.classify tid after <;> rw [cls] at result
      all_goals first | exact classifiedDebug (result.imp (cls.trans ·) (cls.trans ·))
                      | rcases result with h|h <;> cases h
                      | skip
      dsimp only at result
      split at result
      · exact ih _ _ _ result
      · split at result <;> first | exact ih _ _ _ result | rcases result with h|h <;> cases h
  unfold Attempt.run at outcome
  split at outcome
  · rcases outcome with h|h <;> cases h
  · exact restarting _ _ _ _ outcome


namespace SavedDebug

/-- The debug latches come entirely from the installed context. -/
def clear (c : Machine.ThreadContext) : Prop :=
  (c.Debug_Single_Step_Trap_Detected || c.Debug_Breakpoint_Trap_Detected ||
    c.Debug_Bus_Lock_Trap_Detected || c.Debug_Task_Switch_Trap_Detected) = false

private theorem install_clear (c : Machine.ThreadContext) (s : KernelState) :
    Machine.debugPending (c.installUser s) = false ↔ clear c := Iff.rfl

def savedClear : Task.Phase → Prop
  | .parked c | .starting c _ => clear c
  | .syscall e | .blocked e _ | .interrupted e _ => clear e.context
  | _ => True

def saved (k : KernelData) : Prop :=
  ∀ id task, k.task? id = some task → savedClear task.phase

theorem saved_of_stop {h s} (stop : KernelStop h s) : saved s.external := by
  intro id task row
  cases phase : task.phase <;> simp only [savedClear] <;> try trivial
  all_goals
    apply (install_clear _ s).mp
    exact stop.debug id ⟨_, _, _⟩ (by simp [taskResume?, row, phase] <;> exact ⟨rfl, rfl⟩)

theorem debug_of_saved {s : KernelState} (stored : saved s.external)
    (live : ∀ id t, s.external.task? id = some t → t.phase = .user →
      s.external.current = some id → Machine.debugPending s = false) :
    ∀ id r, taskResume? s id = some r → Machine.debugPending (r.ctx.installUser s) = false := by
  intro id r resume
  cases row : s.external.task? id with
  | none => simp [taskResume?, row] at resume
  | some t =>
    have good := stored id t row
    cases phase : t.phase <;> simp [taskResume?, row, phase] at resume <;> rw [phase] at good
    case user =>
      obtain ⟨selected, rfl⟩ := resume
      exact live id t row phase selected
    all_goals cases resume; exact (install_clear _ s).mpr good

theorem saved_tables {k u : KernelData} (h : saved k) (same : u.tasks = k.tasks) : saved u :=
  fun id t row => h id t (by simpa only [KernelData.task?, same] using row)

theorem saved_set {k : KernelData} (h : saved k) (id : Tid) (t : Task) (good : savedClear t.phase) :
    saved (k.setTask id t) := by
  intro key next row
  rw [task?_setTask] at row
  split at row
  · cases row; exact good
  · exact h _ _ row

theorem saved_modify {k : KernelData} (h : saved k) (id : Tid) (f : Task → Task)
    (kept : ∀ t, savedClear t.phase → savedClear (f t).phase) : saved (k.modifyTask id f) := by
  intro key next row
  rw [task?_modifyTask] at row
  split at row
  · obtain ⟨t, hit, rfl⟩ := Option.map_eq_some_iff.mp row
    exact kept _ (h _ _ hit)
  · exact h _ _ row

private theorem attempt_saved {s u : KernelState} {tid} (i : StepInputs)
    (owner : KernelData.UserExecution s.external tid)
    (outcome : Attempt.run P s owner i = .completed u ∨ Attempt.run P s owner i = .syscall u ∨
      ∃ trap, Attempt.run P s owner i = .trap trap u) (old : saved s.external) : saved u.external := by
  apply Procs.attempt_invariant saved tid _ _ _ i owner outcome old
  · intro a b tsc fault ran h
    obtain ⟨back, same | ⟨_, _, _, _, _, _, same⟩⟩ :=
      (ProvableZdr.Gate.FrameProofs.generatedPlatformFrame a b tsc fault ran).changes
    · rw [same]; exact saved_tables h rfl
    · rw [same]; exact saved_set (saved_tables h rfl) _ _ True.intro
  · intro k u trap task h row phase ran
    unfold Attempt.repairWrite? at ran
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨_, _, _, _, _, _, _, _, _, copy, rfl⟩ := ran
    exact saved_modify (saved_tables h (Procs.copyFilePage_tables copy).1) _ _ (fun _ _ => True.intro)
  · intro k u trap fails task h row phase ran
    obtain ⟨_, _, t, start, n, perm, kind, _, _, rfl⟩ := growStack?_eq_some ran
    exact saved_modify (saved_tables h (Procs.grow_tables k t.space start n perm kind).1) _ _ (fun _ _ => True.intro)

private theorem exit_saved (k : KernelData) (id : Tid) (t : Task) (status : ExitStatus)
    (h : saved k) : saved (Syscalls.Exit.beginThread k id t status false) := by
  have retarget := Procs.retarget_invariant saved (fun k tid h => saved_modify h tid _ (fun _ old => old))
    k id t (~~~t.blockedSignals) h
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact h
  · let marked (w : Task.ExitWork) := saved_modify retarget id
      (fun t => Rseq.clear {t with phase := .exiting w, pendingSignals := []}) (fun _ _ => True.intro)
    repeat' split
    all_goals first | exact marked _ | exact saved_tables (marked _) rfl

theorem group_saved (k : KernelData) (pid : ProcessId) (p : Process) (status : ExitStatus)
    (members : List (Tid × Task)) (h : saved k) : saved (VM.startGroupExitMembers k pid p status members) := by
  have fold (code : ExitStatus) (xs : List (Tid × Task)) (v : KernelData) (ok : saved v) :
      saved (xs.foldl (fun u (id, t) => Syscalls.Exit.beginThread u id t code false) v) := by
    induction xs generalizing v with
    | nil => exact ok
    | cons member xs ih => exact ih _ (exit_saved _ _ _ _ ok)
  unfold VM.startGroupExitMembers
  dsimp only
  apply saved_tables (same := rfl)
  apply fold
  exact saved_tables h rfl

end SavedDebug

open SavedDebug

/-- The target of an accepted instruction has clean debug latches at every resumption point. -/
theorem run_debug {h s u i es} (stop : KernelStop h s) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ id r, taskResume? u id = some r → Machine.debugPending (r.ctx.installUser u) = false := by
  have old := saved_of_stop stop
  cases cur : s.external.current with
  | none => simp [Engine.step, cur] at step
  | some id =>
    simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    cases pick : s.external.userExecution? id with
    | none => rw [pick] at step; contradiction
    | some owner =>
      simp only [pick] at step
      cases ran : Attempt.run P s owner i with
      | completed mid =>
        rw [ran] at step; cases step
        exact debug_of_saved (attempt_saved i owner (.inl ran) old) (fun _ _ _ _ _ => attemptDebugClear owner (.inl ran))
      | syscall mid =>
        simp only [ran] at step
        cases caller : mid.external.userExecution? id with
        | none => rw [caller] at step; contradiction
        | some ref =>
          rw [caller] at step; cases step
          have clearCPU := attemptDebugClear owner (.inr ran)
          exact debug_of_saved (saved_set (attempt_saved i owner (.inr (.inl ran)) old) _ _ clearCPU)
            (fun _ _ _ _ _ => clearCPU)
      | trap trap mid =>
        simp only [ran] at step
        cases seen : mid.external.taskAt? id with
        | none => rw [seen] at step; contradiction
        | some ref =>
          rw [seen] at step
          obtain ⟨proc, sig, _, _, rfl⟩ := accepted_trap_groupExit mi owner ran ref step
          exact debug_of_saved (group_saved _ _ _ _ _ (attempt_saved i owner (.inr (.inr ⟨_, ran⟩)) old))
            (fun _ _ _ _ eq => by cases eq)
      | reject | gap => rw [ran] at step; contradiction

end ProvableZdr.Gate.Proof.Extra.KernelStop
