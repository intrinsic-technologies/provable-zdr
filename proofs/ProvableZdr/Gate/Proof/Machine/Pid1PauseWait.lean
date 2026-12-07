import ProvableZdr.Gate.Proof.Sub.KfFields.ParentRaw
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.StartFields
import ProvableZdr.Gate.Proof.Machine.BlockedSend
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # PID 1 blocks in `pause` (34) only on the `.pause` wait

`PauseWaits k`: if PID 1 is blocked at an entry whose number is 34, its wait is `.pause`.

* `PauseWaits.step`: one accepted decision keeps it.
  - An instruction, a schedule, a network event and a clone start keep every wait
    (`Coverage.WaitsKept.run/network`, `ScheduleRows`, `StartFields.completed`).
  - PID 1's own call: a pending `pause` blocks on `.pause` and takes only the empty reply
    (`Cleanup.pid1_pause_reply_frame`); any other number keeps PID 1 off a 34 entry, since a
    blocked phase after the reply carries the replied call's entry (`Pid1Phase.reply`).
  - A child's call or exit stage changes a surviving PID-1 wait only by retiring a reaped PID
    (`Sub.KfFields.ParentRaw.completed/stage`), so `.pause` stays `.pause`.
  - A resume of PID 1 blocked on `.pause` is rejected (`Cleanup.pid1_pause_reject_resume`); a
    resume of PID 1 blocked at another entry keeps that entry (`Resume.Resumed.self`). A resume of
    another task changes PID 1's wait only by a PID retirement (`KernelFrame.RetryRows`).
  - `trigger` and `reapExternal` are rejected.
* `pid1_pause_wait`: the history form, by induction on the length of the archive, from
  `MachineInv` on its sources (as `pause_absorbed`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

namespace Pid1PauseWait

/-- PID 1 blocked at a `pause` entry waits on `.pause`. -/
def PauseWaits (k : KernelData) : Prop :=
  ∀ task entry wait, k.task? pid1 = some task → task.phase = .blocked entry wait →
    Engine.syscallNumber entry.context = 34 → wait = .pause

namespace PauseWaits

theorem of_kept {k u : KernelData} (old : PauseWaits k) (frame : Coverage.WaitsKept k u) :
    PauseWaits u := by
  intro t e w found phase nr
  obtain ⟨b, was, blocked⟩ := frame pid1 e w ⟨t, found, phase⟩
  exact old b e w was blocked nr

/-- A wait that changes only by a PID retirement keeps `.pause`. -/
private theorem of_change {old w : Wait} (pause : old = .pause) (change : KernelFrame.WaitChange old w) :
    w = .pause := by
  subst pause
  cases change
  rfl

theorem of_back {k u : KernelData} (old : PauseWaits k) (back : Sub.KfFields.ParentRaw.WaitBack k u) :
    PauseWaits u := by
  intro t e w found phase nr
  obtain ⟨prior, ⟨b, was, blocked⟩, change⟩ := back.waits ⟨t, found, phase⟩
  exact of_change (old b e prior was blocked nr) change

theorem of_retry {k u : KernelData} {tid : Tid} (old : PauseWaits k)
    (rows : KernelFrame.RetryRows tid k u) (other : tid ≠ pid1) : PauseWaits u := by
  intro t e w found phase nr
  obtain ⟨prior, ⟨b, was, blocked⟩, change⟩ := rows.waits pid1 e w (Ne.symm other) ⟨t, found, phase⟩
  exact of_change (old b e prior was blocked nr) change

end PauseWaits

/-- The raw exit stages of a child: every surviving PID-1 wait was there, up to a PID
retirement. -/
private theorem exitRaw {s : KernelState} {answers tid task work r}
    (mi : MachineInv s) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
      .ok r) :
    Sub.KfFields.ParentRaw.WaitBack s.external r.kernel := by
  obtain ⟨child, facts⟩ := mi.procs
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨init, atInit, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (atInit.symm.trans found)
    simp [Task.exitWork, phase] at alive
  let A (k : KernelData) := Procs.ExitGroupCall.Active child k ∧
    (k.current = some tid ∧ k.task? tid = some task) ∧ Sub.KfFields.ParentRaw.WaitBack s.external k
  obtain ⟨last, body, kernel⟩ := Walk.runOutcome_ok ran
  have kept : Sub.KfFields.ParentRaw.WaitBack s.external last.kernel := by
    apply Walk.retry_exit (P := A) (Q := fun _ k => Sub.KfFields.ParentRaw.WaitBack s.external k) _ _
      (show A s.external from ⟨.of_machine mi facts, ⟨current, found⟩, .refl _⟩) body
    · rintro k id base n perm kind ⟨active, rows, back⟩
      exact ⟨active.grow _ _ _ _ _, (by unfold StackGrowth.grow; split <;> exact rows),
        back.trans (.phase (Sub.KfFields.ParentRaw.PhaseEq.grow
          (show Sub.KfFields.ParentRaw.PhaseEq k k from rfl) ..))⟩
    · rintro ctx post out ⟨active, ⟨selected, owner⟩, back⟩ raw
      exact back.trans (Sub.KfFields.ParentRaw.stage active selected owner phase off raw)
  rw [kernel]
  exact kept

/-- PID 1's own reply on a call other than `pause` leaves it blocked only at that call's
entry. -/
private theorem own_other {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (other : Engine.syscallNumber call.entry.context ≠ 34)
    (step : Engine.step P s (.reply answers) = .next u es) : PauseWaits u.external := by
  intro t e w found phase nr
  obtain ⟨b, was, kept | ⟨_, parked⟩⟩ := (Pid1Phase.reply inv mi step).task t found
  · obtain ⟨_, row, pending⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans was)
    have carried := Coverage.Carries.of_kept kept (entry := e) (.inr (.inl ⟨w, phase⟩))
    rcases carried with eq | ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [pending] at eq <;> cases eq
    exact absurd nr other
  · rw [phase] at parked
    cases parked

/-- One accepted decision keeps `PauseWaits`. -/
theorem PauseWaits.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : PauseWaits s.external) (step : Engine.step P s d = .next u es) : PauseWaits u.external := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  cases d with
  | run i => exact old.of_kept (Coverage.WaitsKept.run mi step)
  | schedule t => exact old.of_kept (ScheduleRows.schedule ready step).waits
  | network id ev => exact old.of_kept (Coverage.WaitsKept.network step)
  | trigger id answers =>
    have reject := VM.engine_trigger_unarmed (p := P) id answers mi.timers.unarmed
    exact (Step.Result.noConfusion (reject.symm.trans step))
  | externalPipeEnd _ => external_pipe_end
  | reapExternal id =>
    obtain ⟨_, facts⟩ := mi.procs
    have reject := reapExternal_rejected (p := P) (pid := id) facts.parents mi.pid1.pid1Process
    exact (Step.Result.noConfusion (reject.symm.trans step))
  | resume tid answers =>
    by_cases parent : tid = pid1
    · subst tid
      obtain ⟨r, ran, hu⟩ := Resume.resume_cases step
      obtain ⟨task0, entry0, wait0, found0, blocked0, off, resumed⟩ := Resume.resume_rows ready
        mi.sockets (ChildCases.reachedWaits inv mi pid1) ran
      by_cases nr0 : Engine.syscallNumber entry0.context = 34
      · have pause := old task0 entry0 wait0 found0 blocked0 nr0
        subst pause
        have reject := Cleanup.pid1_pause_reject_resume answers found0 blocked0 off
          (mi.pid1.pid1Quiet.not_pending found0)
        exact (Step.Result.noConfusion (reject.symm.trans step))
      · subst hu
        intro t e w found phase nr
        obtain rfl := (resumed.self t found).2.2.1 e (.inl ⟨w, phase⟩)
        exact absurd nr nr0
    · exact old.of_retry (KernelFrame.resume mi step).passive parent
  | reply answers =>
    rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, current, branch⟩
    · obtain ⟨_, facts⟩ := mi.procs
      simp [KernelData.notifyParent, facts.noNotification] at notify
    rcases branch with ⟨call, r, pending, ran, done_⟩ | ⟨task, work, r, found, phase, ran, done_⟩ |
      ⟨task, r, found, phase, ran, done_⟩ | ⟨task, ctx, addr, r, found, phase, ran, delivered⟩
    · by_cases parent : tid = pid1
      · subst tid
        by_cases nr0 : Engine.syscallNumber call.entry.context = 34
        · have pause := Cleanup.pid1_pause_reply_frame mi.pid1.pid1Quiet pending nr0
            (mi.pid1.pid1Process.seccomp call) answers
          cases answers with
          | cons a rest => rw [pause] at step; contradiction
          | nil =>
            obtain ⟨_, t', edge, _, was, blocked, _⟩ := pause
            cases (Step.Result.next.inj (edge.symm.trans step)).1
            intro t e w found phase _
            cases Option.some.inj (was.symm.trans found)
            rw [blocked] at phase
            cases phase
            rfl
        · exact own_other inv mi call nr0 step
      · exact old.of_back (Sub.KfFields.ParentRaw.completed mi pending parent ran done_)
    · obtain ⟨handled, _⟩ := Pid1Phase.exit_kept inv mi current found phase ran
      exact (old.of_back (exitRaw mi current found phase ran)).of_kept
        (ScheduleRows.complete handled.2.1 handled.2.2 done_).waits
    · exact (ChildCases.noExecPhase mi found phase).elim
    · exact old.of_kept (StartFields.completed mi found phase ran delivered).waits

/-- Copy of `KernelPc.reached_snoc` (private there; also copied in `Machine/PauseAbsorbed.lean`). -/
private theorem reached_snoc {g : List Edge} {x : Edge} {t : KernelState}
    (r : Reached installed (g ++ [x]) t) :
    Engine.step P x.before x.decision = .next x.after x.events ∧ x.after = t := by
  generalize hg : g ++ [x] = g2 at r
  cases r with
  | boot _ _ => simp at hg
  | snoc _ step =>
    obtain ⟨_, he⟩ := List.append_inj' hg rfl
    simp only [List.cons.injEq, and_true] at he
    subst he
    exact ⟨step, rfl⟩

/-- At boot PID 1 runs user code. -/
private theorem boot {s : KernelState} (r : Reached installed [] s) : PauseWaits s.external := by
  generalize hg : ([] : List Edge) = g at r
  cases r with
  | boot _ loaded =>
    intro t e w found phase _
    obtain ⟨init, at0, user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (at0.symm.trans found)
    rw [user] at phase
    cases phase
  | snoc _ _ => simp at hg

end Pid1PauseWait

open Pid1PauseWait in
/-- PID 1 blocks in `pause` (34) only on the `.pause` wait, given `MachineInv` on the archive's
sources (`SourceFacts.prefixMachine`). -/
theorem pid1_pause_wait {h s w} (pmi : ∀ e ∈ h, MachineInv e.before)
    (inv : Invariant installed h s w) :
    ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.syscallNumber entry.context = 34 → wait = .pause := by
  suffices all : ∀ n {h s w}, h.length = n → (∀ e ∈ h, MachineInv e.before) →
      Invariant installed h s w → PauseWaits s.external from all _ rfl pmi inv
  intro n
  induction n with
  | zero =>
    intro h s w len _ inv
    obtain rfl := List.eq_nil_of_length_eq_zero len
    exact Pid1PauseWait.boot inv.reached
  | succ n ih =>
    intro h s w len pmi inv
    have ne : h ≠ [] := by rintro rfl; simp at len
    obtain ⟨g, x, rfl⟩ : ∃ g x, h = g ++ [x] :=
      ⟨h.dropLast, h.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
    obtain ⟨w0, i0⟩ := inv.prefix g.length x (by simp)
    rw [List.take_left' rfl] at i0
    obtain ⟨step, rfl⟩ := Pid1PauseWait.reached_snoc inv.reached
    have before : PauseWaits x.before.external :=
      ih (by simpa using len) (fun e m => pmi e (List.mem_append_left _ m)) i0
    exact before.step i0 (pmi x (List.mem_append_right _ (List.mem_singleton_self x))) step

end ProvableZdr.Gate.Proof
