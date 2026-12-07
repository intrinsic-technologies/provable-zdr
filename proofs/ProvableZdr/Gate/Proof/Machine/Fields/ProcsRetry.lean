import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryWait
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryWrite

namespace ProvableZdr.Gate.Proof.Fields.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs ProvableZdr.Gate.Proof.Procs.Retry

/-- Resume the process rows for every gate wait other than pause and sleep. -/
theorem resume_retry_facts {s u : KernelState} {es tid answers child}
    (mi : MachineInv s) (old : ProvableZdr.Gate.Proof.Procs.Facts s.external child)
    (paused : ¬ ∃ t e, s.external.task? tid = some t ∧ t.phase = .blocked e .pause)
    (sleeping : ¬ ∃ t e timer, s.external.task? tid = some t ∧ t.phase = .blocked e (.sleep timer))
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    ∃ child : Option Tid, ProvableZdr.Gate.Proof.Procs.Facts u.external child := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  have h := ProvableZdr.Gate.Proof.Procs.HandlerState.of_machine mi old
  obtain ⟨t, e, wait, found, blocked, _, _⟩ := Resume.resume_rows h.ready mi.sockets (old.waits tid) ran
  have gate := old.waits tid t e wait found blocked
  refine ⟨child, ?_⟩
  cases wait <;> try exact False.elim gate
  case pause => exact (paused ⟨_, _, found, blocked⟩).elim
  case sleep => exact (sleeping ⟨_, _, _, found, blocked⟩).elim
  case child => exact resume_wait4 old h.noKvm h.ready h.empty mi.sockets found blocked ran
  case pipeRead => exact resume_pipe_read h mi.sockets found blocked ran
  case pipeReadv => exact resume_pipe_readv h mi.sockets found blocked ran
  case pipeWrite => exact resume_pipe_write h mi.sockets found blocked ran
  case pipeWritev => exact resume_pipe_writev h mi.sockets found blocked ran
  case socket wait =>
    cases wait <;> try exact False.elim gate
    case vsock op =>
      cases op with
      | connect => exact resume_vsock_connect h mi.sockets found blocked ran
      | send => exact resume_vsock_send h mi.sockets found blocked ran
      | receive => exact resume_vsock_receive h mi.sockets found blocked ran

end ProvableZdr.Gate.Proof.Fields.Procs
