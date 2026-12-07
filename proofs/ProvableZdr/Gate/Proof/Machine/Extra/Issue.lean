import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Machine.ChildKept

/-! The historical issuing instruction and every intervening saved entry. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The new edge adds both its endpoints to the interval carrying a saved entry. -/
theorem issued_next {h tid e} (prior : issued h tid e) (x : Edge)
    (before : ∃ t, x.before.external.task? tid = some t ∧ entryOf t.phase = some e)
    (after : ∃ t, x.after.external.task? tid = some t ∧ entryOf t.phase = some e) :
    issued (h ++ [x]) tid e := by
  obtain ⟨pre, issuing, tail, inputs, owner, mid, rfl, run, attempt, capture, carried⟩ := prior
  refine ⟨pre, issuing, tail ++ [x], inputs, owner, mid, by simp, run, attempt, capture, ?_⟩
  intro y member k endpoint
  rcases List.mem_append.mp member with old | last
  · exact carried y old k endpoint
  · obtain rfl := List.mem_singleton.mp last
    simp only [List.mem_cons, List.not_mem_nil, or_false] at endpoint
    rcases endpoint with rfl | rfl
    · exact before
    · exact after

theorem saved_entry {a b : Task} (keep : TaskKeeps a b) {e} (end_ : entryOf b.phase = some e) :
    entryOf a.phase = some e := by
  have waiting (w : ChildWaiting a.phase e) : entryOf a.phase = some e := by
    rcases w with ⟨_, phase⟩ | ⟨_, phase⟩ <;> simp [phase, entryOf]
  cases phase : b.phase <;> simp [phase, entryOf] at end_
  case syscall => subst e; rw [keep.2.2.1 _ phase]; rfl
  case blocked => subst e; exact waiting (keep.2.2.2.1 _ (.inl ⟨_, phase⟩))
  case interrupted => subst e; exact waiting (keep.2.2.2.1 _ (.inr ⟨_, phase⟩))

/-- A surviving entry extends its issuing history using only the source and target task rows. -/
theorem issue_of_task_rows {h s u} (stop : KernelStop h s) (d : Decision) (es : List Event)
    (kept : ∀ id new, u.external.task? id = some new → ∃ old, s.external.task? id = some old ∧ TaskKeeps old new) {tid t e}
    (hit : u.external.task? tid = some t) (entry : entryOf t.phase = some e) :
    issued (h ++ [⟨s, d, u, es⟩]) tid e := by
  obtain ⟨prior, was, frame⟩ := kept _ _ hit
  have atSource := saved_entry frame entry
  exact issued_next (stop.issue _ _ _ was atSource) _ ⟨_, was, atSource⟩ ⟨_, hit, entry⟩

/-- Any step framed by `ChildKept` can extend an existing issue witness. -/
theorem issue_of_kept {h s u} (stop : KernelStop h s) (d : Decision) (es : List Event)
    (kept : ChildKept s.external u.external) {tid t e}
    (hit : u.external.task? tid = some t) (entry : entryOf t.phase = some e) :
    issued (h ++ [⟨s, d, u, es⟩]) tid e :=
  issue_of_task_rows stop d es kept.tasks hit entry

/-- The syscall branch supplies the actual selected task and the post-attempt capture.
All other entries must have crossed the instruction from its source. -/
theorem run_issue {h s u i es} (stop : KernelStop h s) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) {tid t e}
    (hit : u.external.task? tid = some t) (entry : entryOf t.phase = some e) :
    issued (h ++ [⟨s, .run i, u, es⟩]) tid e := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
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
        exact issue_of_kept stop _ _ (ChildKept.attempt platform i owner (.inl ran)) hit entry
      | syscall mid =>
        simp only [ran] at step
        cases found : mid.external.userExecution? id with
        | none => rw [found] at step; contradiction
        | some caller =>
          rw [found] at step; cases step
          have origin := ChildKept.attempt platform i owner (.inr (.inl ran))
          have splitRow := hit
          change (mid.external.setTask id {caller.task with phase := .syscall ⟨Machine.ThreadContext.capture mid⟩}).task? tid = some t at splitRow
          rw [task?_setTask] at splitRow
          split at splitRow
          · rename_i same
            subst tid
            cases splitRow
            cases entry
            exact ⟨h, _, [], i, owner, mid, rfl, rfl, ran, rfl, by simp⟩
          · obtain ⟨prior, was, frame⟩ := origin.tasks _ _ splitRow
            have old := saved_entry frame entry
            exact issued_next (stop.issue _ _ _ was old) _ ⟨_, was, old⟩ ⟨_, hit, entry⟩
      | trap trap mid =>
        simp only [ran] at step
        cases found : mid.external.taskAt? id with
        | none => rw [found] at step; contradiction
        | some ref =>
          rw [found] at step
          have outcome : Attempt.run P s owner i = .completed mid ∨ Attempt.run P s owner i = .syscall mid ∨
              ∃ fault, Attempt.run P s owner i = .trap fault mid := .inr (.inr ⟨trap, ran⟩)
          have start := ChildKept.attempt platform i owner outcome
          obtain ⟨root, groups, threads⟩ := Files.attempt_processes platform i owner outcome
          apply issue_of_kept stop _ _ (start.trans (ChildKept.trapped_default ref
            (root.trans mi.pid1.pid1Process.rootNamespace) _ _ step)) hit entry
          · obtain ⟨init, row, leader, _, _⟩ := mi.pid1.pid1Process.task
            apply Option.map_eq_some_iff.mp
            rw [threads, row, Option.map_some, leader]
          · intro p present signal
            apply forcedHandler_of_disposition
            exact mi.defaultActions _ _ (by simpa only [KernelData.process?, groups] using present) signal
      | reject | gap => rw [ran] at step; contradiction

end ProvableZdr.Gate.Proof.Extra.KernelStop
