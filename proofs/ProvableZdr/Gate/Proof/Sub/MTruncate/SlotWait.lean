import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRet
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! A PID-1 wait4 entry whose completion PID 1 can see was completed by a PID-1 call record.

A blocked wait4 is completed only by `.resume pid1` (routed: `Pid1WaitBlockedKept`), which records
the call. A pending one holds the CPU (routed: `Pid1PendingCurrent`): a reply records it, `run` and
`resume` are rejected, a schedule to PID 1 changes nothing and to another task is rejected, and a
network event leaves PID 1's context alone. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserProofs Census

private theorem none_of_carries {s : KernelState} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (carry : Coverage.Carries task.phase entry) :
    Control.scrubContext s = none := by
  cases vis : Control.scrubContext s with
  | none => rfl
  | some ctx => exact (scrub_not_carries vis found carry).elim

private theorem pending_record {h s w d u es} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (step : Engine.step P s d = .next u es) :
    (∃ c, Edge.call ⟨s, d, u, es⟩ = some c ∧ c.tid = pid1) ∨ Control.scrubContext u = none := by
  have dark : Control.scrubContext s = none := none_of_carries found (.inl phase)
  obtain ⟨ref, at_, eq⟩ := LinuxUserProofs.taskAt?_of_task? found
  cases d with
  | reply a =>
    left
    have pend : ref.task.phase.syscallEntry?.isSome = true := by
      simp [eq, phase, Task.Phase.syscallEntry?]
    have p : s.external.pendingSyscall? pid1 = some ⟨ref, cur, pend⟩ := by
      simp [KernelData.pendingSyscall?, at_, cur, pend]
    unfold Edge.call
    simp [cur, p]
  | run i =>
    have none : s.external.userExecution? pid1 = none := by
      simp [KernelData.userExecution?, at_, eq, phase, Task.Phase.isUser]
    simp [Engine.step, cur, none] at step
  | resume t a =>
    simp [Engine.step, cur, KernelData.currentTask?, found, phase] at step
  | schedule t =>
    right
    simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step
    unfold Engine.schedule at step
    by_cases ht : t = pid1
    · subst ht
      simp [at_, cur, eq, phase] at step
      rw [← step.1]; exact dark
    · cases at' : s.external.taskAt? t with
      | none => simp [at'] at step
      | some r =>
        have ht' : pid1 ≠ t := Ne.symm ht
        simp [at', cur, found, phase, ht'] at step
        split at step <;> (try split at step) <;> simp at step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal inv mi step).elim
  | trigger id answers => exact (Pid1Phase.trigger inv mi step).elim
  | network id ev =>
    right
    rw [Census.scrubContext_network step]; exact dark

/-- Preservation of the blocked wait at a single source state. -/
def WaitBlockedAt (s : KernelState) : Prop :=
  ∀ {d u es task entry wait}, Engine.step P s d = .next u es →
    s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    Engine.syscallNumber entry.context = 61 → (∀ a, d ≠ .resume pid1 a) →
    ∃ t', u.external.task? pid1 = some t' ∧ Coverage.Carries t'.phase entry

/-- A visible completion of a PID-1 wait4 entry is a PID-1 call record. -/
theorem wait_record_at (pending : Pid1PendingCurrent)
    {h : List Edge} {e : Edge} {w : Cursor} (inv : Invariant installed h e.before w)
    (blocked : WaitBlockedAt e.before) (machines : ∀ x ∈ h, MachineInv x.before) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    {task : Task} {entry : SyscallEntry} (found : e.before.external.task? pid1 = some task)
    (carry : Coverage.Carries task.phase entry) (nr : Engine.syscallNumber entry.context = 61)
    {ctx : LinuxUser.Machine.ThreadContext} (vis : Control.scrubContext e.after = some ctx) :
    ∃ c, e.call = some c ∧ c.tid = pid1 := by
  obtain ⟨s, d, u, es⟩ := e
  dsimp only at *
  rcases carry with phase | ⟨wt, phase⟩ | ⟨code, phase⟩
  · have cur := pending inv machines found phase
    rcases pending_record inv mi cur found phase step with rec | dark
    · exact rec
    · rw [dark] at vis; cases vis
  · by_cases res : ∃ a, d = .resume pid1 a
    · obtain ⟨a, rfl⟩ := res
      unfold Edge.call
      simp [found, phase]
    · obtain ⟨t', found', carry'⟩ := blocked step found phase nr (fun a eq => res ⟨a, eq⟩)
      exact (scrub_not_carries vis found' carry').elim
  · have saved := mi.pid1Ctx.2 task found
    rw [phase] at saved
    exact saved.elim

end ProvableZdr.Gate.Proof.Sub.MTruncate
