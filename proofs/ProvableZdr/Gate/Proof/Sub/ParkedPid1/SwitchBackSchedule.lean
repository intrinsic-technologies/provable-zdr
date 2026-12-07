import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.CallSetup.FrameSwitch

/-! A switch from another task or an idle processor restores PID 1 from its parked row. -/

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A successful selection of a parked task installs its entire user context, whether
the old processor was idle, in user mode, or running an administrative phase. -/
private theorem install_parked {s u : KernelState} {es tid t ctx}
    (off : s.external.current ≠ some tid) (found : s.external.task? tid = some t)
    (parked : t.phase = .parked ctx)
    (groupLive : (s.external.process? t.process).bind (·.groupExit) = none)
    (quiet : t.signalPending = false) (refresh : t.rseqNotify = false)
    (step : Engine.step P s (.schedule tid) = .next u es) :
    u = {ctx.installUser s with external := u.external} ∧ es = [] ∧
      u.external.current = some tid ∧ u.external.task? tid = some {t with phase := .user} := by
  let resumed (k : KernelData) : KernelState := {ctx.installUser s with
    external := ({k with current := some tid} : KernelData).setTask tid {t with phase := .user}}
  have finish k (delivered : Engine.deliverSignals P (resumed k) tid [] = .next u es) :
      u = {ctx.installUser s with external := u.external} ∧ es = [] ∧
      u.external.current = some tid ∧ u.external.task? tid = some {t with phase := .user} := by
    have row : (resumed k).external.task? tid = some {t with phase := .user} := by
      simp [resumed, task?_setTask]
    have still := VM.deliverSignals_quiet (s := resumed k) (t := tid) (p := P)
      (by simp [row]; exact quiet) (by simp [row, refresh]) [] none
    obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (still.symm.trans delivered)
    exact ⟨rfl, rfl, rfl, row⟩
  obtain ⟨ref, atTarget, eq⟩ := taskAt?_of_task? found
  have noWork : t.exitWork = none := by simp [Task.exitWork, parked]
  have sched : Engine.schedule P s tid = .next u es := by
    simp only [Engine.step] at step
    split at step <;> first | contradiction | exact step
  cases current : s.external.current with
  | none =>
    apply finish s.external
    simp [Engine.schedule, Id.run, atTarget, eq, parked, groupLive, noWork, current] at sched
    exact sched
  | some who =>
    have other : who ≠ tid := fun same => off (current.trans (congrArg some same))
    cases lookup : s.external.task? who with
    | none => simp [Engine.schedule, Id.run, atTarget, eq, parked, groupLive, current, other, lookup] at sched
    | some outgoing =>
      cases phase : outgoing.phase with
      | user =>
        exact finish _ (CallSetup.parked_switch_delivery other current lookup phase found parked groupLive step)
      | _ =>
        all_goals simp [Engine.schedule, Id.run, atTarget, eq, parked, groupLive, noWork, current,
          other, lookup, phase] at sched
        all_goals exact finish s.external sched

/-- The reached-machine rows exclude all other phase choices for PID 1. In particular, a
schedule cannot complete a blocked call. Its resume must already have produced a parked row. -/
theorem switchIn_restoresUser {s u : KernelState} {es} (mi : MachineInv s)
    (off : s.external.current ≠ some pid1) (step : Engine.step P s (.schedule pid1) = .next u es) :
    ∃ t ctx, s.external.task? pid1 = some t ∧ t.phase = .parked ctx ∧
      u = {ctx.installUser s with external := u.external} ∧ es = [] ∧
      u.external.current = some pid1 ∧ u.external.task? pid1 = some {t with phase := .user} := by
  obtain ⟨t, found, pid, _, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨p, row, alive, _⟩ := mi.pid1.pid1Process.group
  have live : (s.external.process? t.process).bind (·.groupExit) = none := by
    rw [pid, row]; exact alive
  have saved := mi.pid1Ctx.2 t found
  have good := (mi.pid1.settled _ found).phase
  have sched : Engine.schedule P s pid1 = .next u es := by
    simp only [Engine.step] at step
    split at step <;> first | contradiction | exact step
  obtain ⟨ref, hit, which⟩ := taskAt?_of_task? found
  have different := beq_eq_false_iff_ne.mpr off
  cases phase : t.phase with
  | parked ctx =>
    exact ⟨t, ctx, found, phase, install_parked off found phase live
      (mi.pid1.pid1Quiet.not_pending found) (mi.childCalls.refresh mi.procs.choose_spec.tasks found) step⟩
  | starting _ _ | exec | interrupted _ _ =>
    all_goals rw [phase] at saved; exact saved.elim
  | exiting _ => rw [phase] at good; exact good.elim
  | user | syscall _ | trapped _ | blocked _ _ =>
    all_goals simp [Engine.schedule, Id.run, hit, which, different, phase, live] at sched

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
