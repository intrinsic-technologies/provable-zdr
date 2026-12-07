import ProvableZdr.Gate.Proof.Sub.ReplySite.ErrorKernel
import ProvableZdr.Gate.Contracts.Launch.ForkDispatchOrigin
import ProvableZdr.Gate.Contracts.Wire.AttestPacketReturn

namespace ProvableZdr.Gate.Proof.Sub.ReplySite
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Wire

/-- A completed handler reply at REP restores PID 1 in the sleep wrapper and
changes precisely its task phase in the kernel. -/
theorem error_return {h s w answers u es args n} (inv : Invariant installed h s w)
    (owner : siteAt h s = .reply) (ran : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some ⟨pid1, 230, args, some n⟩) :
    ∃ p : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some p ∧
      args.arg1 = 1 ∧ args.arg2 = 1 ∧ args.arg3 = 0x44bfb0 ∧
      u.external = s.external.setTask pid1 {p.task with phase := .user} ∧ u.RIP = 0x40034b := by
  obtain ⟨p, pending, nr, arguments, _⟩ := Contracts.Attempt.call_reply rfl call
  obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task p
  have held : Contracts.Reply.SavedEntry s p.entry := ⟨p.task, found, .inl phase⟩
  have number : (Engine.syscallNumber p.entry.context).toNat = 230 := nr.symm
  have on := saved_sleep_span inv owner held number
  obtain ⟨ret, _, clock, absolute, ptr, _⟩ := SealSite.release_issue inv found (.inl phase) on
  change args = Engine.syscallArguments p.entry.context at arguments
  obtain ⟨r, dispatch, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process ran call rfl
  change Syscalls.execute s.external 230 args answers _ = .ok r at dispatch
  rw [arguments] at dispatch
  have route : catalog.lookup 230 = some (fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) := rfl
  obtain ⟨last, body, _, _, _⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  have shape := KernelFrame.stack_retries (Q := fun out _ => (∃ v, out = .returns v) ∨ out = .blocked)
    (fun _ run => SealSite.sleep_run_shape _ run) body
  rcases shape with ⟨v, returned⟩ | blocked
  · have same := error_dispatch_kernel inv p.selected clock absolute ptr dispatch returned
    obtain ⟨caller, resumed⟩ := Contracts.Attempt.complete_returns returned (fun task row => by
      rw [same] at row
      exact ⟨inv.endpoint.pid1Quiet.not_pending row, ((reached_machineInv inv).pid1.settled task row).notify⟩) done_
    have callerRow := (Contracts.Attempt.ref_task caller).1
    have callerPhase := (Contracts.Attempt.ref_task caller).2.1
    have rowsEq := congrArg (fun k : KernelData => k.task? pid1) same
    have taskEq := Option.some.inj (callerRow.symm.trans (rowsEq.trans found))
    have entryEq := Task.Phase.syscall.inj ((taskEq ▸ callerPhase).symm.trans phase)
    refine ⟨p, pending, arguments ▸ clock, arguments ▸ absolute, arguments ▸ ptr, ?_, ?_⟩
    · change u.external = _
      rw [resumed]
      change r.kernel.setTask pid1 {caller.task with phase := .user} = _
      rw [taskEq]
      exact congrArg (fun k : KernelData => k.setTask pid1 {p.task with phase := .user}) same
    · rw [resumed]
      change caller.entry.returnPoint.rip = _
      rw [entryEq, ret]
  · obtain ⟨grown, timer, _, _, ⟨restart, row⟩, _⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply
        ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) p dispatch blocked
    have after := blocked_completion_phase blocked done_ pid1
    rw [row] at after
    cases hit : u.external.task? pid1 with
    | none => rw [hit] at after; cases after
    | some t =>
      rw [hit] at after
      have parked : t.phase = .blocked p.entry (.sleep timer) := Option.some.inj after
      have absent := (blocked_packet_call call rfl hit parked).2
      cases absent

end ProvableZdr.Gate.Proof.Sub.ReplySite
