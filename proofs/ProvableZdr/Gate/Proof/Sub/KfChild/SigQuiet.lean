import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Sub.KfChild.Delivery
import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigStep

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.KfSigkill

private theorem no_killed_at_of_group
    {u : KernelData} {t : Task} {p : Process}
    (group : u.process? t.process = some p) (live : p.groupExit = none) :
    ¬ KilledAt u t.process := by
  intro killed
  obtain ⟨status, killed⟩ := killed
  rw [group, Option.bind_some] at killed
  simp [live] at killed

private theorem quiet_task_of_sigStep
    {owner : Tid} {k u : KernelData} (sig : SigStep owner k u)
    {q : Tid} {t old : Task} {p : Process}
    (q_pid1 : q ≠ pid1) (q_owner : q ≠ owner)
    (found : u.task? q = some t) (was : k.task? q = some old)
    (process : t.process = old.process)
    (group : u.process? t.process = some p) (live : p.groupExit = none)
    (old_quiet : old.signalPending = false) : t.signalPending = false := by
  have noKilled : ¬ KilledAt u t.process := no_killed_at_of_group group live
  have oldWake : old.sharedSignalWake = false := by
    cases wake : old.sharedSignalWake with
    | false => rfl
    | true =>
      have bad : old.signalPending = true := by
        simp [Task.signalPending, wake]
      rw [old_quiet] at bad
      contradiction
  have oldEmpty : old.unblockedSignals old.pendingSignals = [] := by
    cases pending : old.unblockedSignals old.pendingSignals with
    | nil => rfl
    | cons info rest =>
      have bad : old.signalPending = true := by
        simp [Task.signalPending, pending]
      rw [old_quiet] at bad
      contradiction
  have finalWake : t.sharedSignalWake = false := by
    cases wake : t.sharedSignalWake with
    | false => rfl
    | true =>
      rcases sig.wake q t q_pid1 found wake with old | killed | own
      · obtain ⟨before, beforeFound, oldWake'⟩ := old
        rw [was] at beforeFound
        cases beforeFound
        rw [oldWake] at oldWake'
        contradiction
      · exact (noKilled killed).elim
      · exact (q_owner own).elim
  have finalEmpty : t.unblockedSignals t.pendingSignals = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro info mem
    obtain ⟨pending, unblocked⟩ := List.mem_filter.mp mem
    have blocked : Signal.member t.blockedSignals info.number = true := by
      rcases sig.pending q t q_pid1 found info pending with oldMem | killed | own
      · obtain ⟨before, beforeFound, beforeMem⟩ := oldMem
        have beforeEq : before = old := Option.some.inj (beforeFound.symm.trans was)
        subst before
        have mask := sig.mask q t old q_owner found was
        cases current : Signal.member t.blockedSignals info.number with
        | true => rfl
        | false =>
          exfalso
          have oldMem' : info ∈ old.unblockedSignals old.pendingSignals := by
            unfold Task.unblockedSignals
            apply List.mem_filter.mpr
            rw [mask] at unblocked
            exact ⟨beforeMem, unblocked⟩
          rw [oldEmpty] at oldMem'
          simpa using oldMem'
      · exact (noKilled killed.2).elim
      · exact (q_owner own.1).elim
    rw [blocked] at unblocked
    simp at unblocked
  simp [Task.signalPending, finalWake, finalEmpty]

theorem source_engine_quiet {s : KernelState} (mi : MachineInv s)
    {q : Tid} {t : Task} {p : Process}
    (child : q ≠ pid1) (engine : childExecutable s q = some 4)
    (found : s.external.task? q = some t)
    (group : s.external.process? t.process = some p)
    (active : t.exitWork = none) (live : p.groupExit = none) :
    t.signalPending = false := by
  obtain ⟨_, facts⟩ := mi.procs
  have valid := facts.tasks
  simp only [KernelData.tasksValid, Bool.and_eq_true] at valid
  have here := List.all_eq_true.mp valid.2 (q, t)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at here
  have status : p.exitStatus = none := by
    simpa [group] using here.1.1.1.1.1.2
  have process : s.external.process? q.toProcessId = some p :=
    facts.leaders q t found ▸ group
  have clean : ∀ info, info ∈ t.pendingSignals ∨ info ∈ p.sharedPending →
      info.number ≠ Signal.SIGKILL := by
    intro info mem killed
    have dying := mi.masks.2 q t p found process active live info mem killed
    let fatal : ExitStatus → Bool := fun st => match st with
      | .killed sig _ => sig == Signal.SIGKILL
      | _ => false
    change ((s.external.process? q.toProcessId).any (fun p => p.groupExit.any fatal || p.exitStatus.any fatal) ||
      (s.external.task? q).any (fun t => t.exitWork.any (fun w => fatal w.status))) = true at dying
    simp [process, found, active, live, status, fatal] at dying
  exact mi.childCalls.quiet q t p child found engine group active live clean

end ProvableZdr.Gate.Proof.Sub.KfChild
