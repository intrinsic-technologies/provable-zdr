import ProvableZdr.Gate.Contracts.Sink.ReplyOutcome
import ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Contracts.Attempt

/-- Every accepted nanosleep reply either parks PID 1 on the measured syscall
entry or returns an ordinary errno while preserving the pending caller. -/
theorem sleep_reply_direct {h s r answers} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 230 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : replySafe.Direct pid1 r := by
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute
      (Time.Nanosleep.Arguments.decode raw))) := rfl
  obtain ⟨last, body, _, _, _⟩ := Cleanup.OpenEvents.dispatch_outcome_release route ran
  have shape : (∃ v, r.outcome = .returns v ∧ Errno.restartCode? v = none) ∨ r.outcome = .blocked := by
    apply KernelFrame.stack_retries (Q := fun o _ => (∃ v, o = .returns v ∧ Errno.restartCode? v = none) ∨
      o = .blocked) _ body
    intro ctx after out grown inner
    rcases Contracts.Sink.sleep_entry_outcome _ inner with ⟨v, eq⟩ | parked
    · exact .inl ⟨v, eq, (sleep_return_facts _ (eq ▸ inner)).2⟩
    · exact .inr parked
  obtain ⟨cur, found, phase⟩ := pendingSyscall_lookup call
  rcases shape with ⟨v,out,normal⟩ | parked
  · have growth := catalog_return_growth route src.machine.pid1.noKvm
      (fun inner => (sleep_return_facts _ inner).1) ran out
    have atR : r.kernel.task? pid1 = some call.task := by
      simpa only [KernelData.task?, growth.quiet.tasks] using found
    obtain ⟨next, pending, task, _⟩ := pendingSyscall?_of (growth.quiet.current.trans cur) atR phase
    simp only [replySafe.Direct, out]
    exact ⟨normal, next, pending, task ▸ src.machine.pid1.pid1Quiet.not_pending found,
      task ▸ src.extra.prefixRest.noNotify _ _ found⟩
  · obtain ⟨grown, timer, growth, rows⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
      ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) call ran parked
    obtain ⟨core, ⟨restart, atR⟩, _⟩ := rows
    simp only [replySafe.Direct, parked]
    exact ⟨(congrArg KernelData.current core).trans (growth.quiet.current.trans cur),
      .inr ⟨_,call.entry,.sleep timer,atR,rfl⟩⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
