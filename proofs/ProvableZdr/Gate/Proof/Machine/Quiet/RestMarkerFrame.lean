import ProvableZdr.Gate.Proof.Machine.Quiet.RestPeerPause
import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyAll
import ProvableZdr.Gate.Proof.Sub.IoRetry.Frame
import ProvableZdr.Gate.Proof.Sub.IoRetry.GrewCore
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentRetries

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs Sub.IoRetry

/-- The retried marker is still held by the reporter's own status descriptor.
This supplies the transfer frame at its source, including for a fatal SIGPIPE. -/
theorem marker_retry_rows {h s w tid answers u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf) (child : tid ≠ pid1)
    (step : Engine.step P s (.resume tid answers) = .next u es) (write : MarkerRetry s tid) :
    ∃ t en, s.external.task? tid = some t ∧ IoRetryRows s.external u.external tid t en := by
  obtain ⟨t, en, file, found, _, _, blocked⟩ := write
  let buf := (Engine.syscallArguments en.context).arg2
  let wait := Wait.pipeWrite file buf 1 0
  have gate : childExecutable s tid ≠ some 4 := fun engine =>
    src.extra.replay.noWaiting safe child found engine en (.inl ⟨wait, blocked⟩)
  obtain ⟨_, _, _, p, _, _, _, _, walk⟩ := Extra.ChildTrack.incarnation
    src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  have slot : descriptorId s tid p.statusFd = some file := by
    rcases walk.last.1.2 gate _ _ _ found blocked with ⟨_, _, impossible⟩ | ⟨_, _, f, desc, kind⟩
    · cases impossible
    · cases kind
      exact desc
  simp only [descriptorId, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at slot
  obtain ⟨table, tableRow, desc, descRow, fileId⟩ := slot
  have retains : Retains s.external file := ⟨t.fileTable, table, p.statusFd, desc, tableRow, descRow, fileId⟩
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  refine ⟨t, en, found, ?_⟩
  change IoRetryRows s.external result.kernel tid t en
  rw [kernel]
  have mi := src.machine
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have pipe : ∃ f b n d, wait = .pipeWrite f b n d := ⟨file, buf, 1, 0, rfl⟩
  have frame := resume_frame bodyFrames retryGrowthOwn
    ⟨mi.peerPages, ready, mi.pid1.noKvm, mi.sockets⟩ found blocked (Or.inr (.inr (.inl pipe)))
    (solo_of_leaders mi.procs.choose_spec.leaders found) (fun _ => .inr (.inr (.inl pipe)))
    (fun f mem => by
      obtain rfl : f = file := List.mem_singleton.mp mem
      exact retains) body
  exact frame.rows

end ProvableZdr.Gate.Proof.QuietRest
