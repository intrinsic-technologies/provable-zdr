import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedReply
import ProvableZdr.Gate.Proof.Sub.KfSigkill.RangedResume
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `Ranged` at every reached state

The history induction: boot (`ranged_boot`), then each decision (`ranged_step`). The source facts
(`Invariant`, `MachineInv`) at each reached state are a premise (`fields`, the main proof's
`faithful_fields`), so this file does not import the joint history. Two families of handler facts
are premises too: the resumed bodies (`ResumeBodies`) and the reply handlers and exit stages
(`ReplyRanged`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- At a source state, every permitted reply handler and every exit stage keeps `Ranged`. -/
def ReplyRanged : Prop :=
  ∀ {h s w u es answers}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      Spec.Gate.permittedCall installed (Edge.mk s (.reply answers) u es) c) →
    (∀ t (call : KernelData.PendingSyscall s.external t) r,
      s.external.current = some t → s.external.pendingSyscall? t = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      Ranged s.external → Ranged r.kernel) ∧
    (∀ t task work r, s.external.current = some t → s.external.task? t = some task →
      task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s t r = .next u es → Ranged s.external → Ranged u.external)

/-- Each decision keeps `Ranged`. -/
theorem ranged_step (bodies : ResumeBodies) (replies : ReplyRanged) {h s w d u es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (allowed : ∀ c, (Edge.mk s d u es).call = some c → Spec.Gate.permittedCall installed (Edge.mk s d u es) c)
    (step : Engine.step P s d = .next u es) (r : Ranged s.external) : Ranged u.external := by
  cases d with
  | run inputs => exact ranged_run mi step r
  | reply answers =>
    obtain ⟨handler, exiting⟩ := replies inv mi step allowed
    exact ranged_reply inv mi handler exiting step r
  | resume tid answers => exact ranged_resume bodies mi step r
  | schedule t => exact ranged_schedule mi step r
  | network => exact ranged_environment step (.inl ⟨_, _, rfl⟩) r
  | trigger => exact ranged_environment step (.inr (.inl ⟨_, _, rfl⟩)) r
  | externalPipeEnd _ => external_pipe_end
  | reapExternal => exact ranged_environment step (.inr (.inr ⟨_, rfl⟩)) r

/-- `Ranged` at every reached state whose history has only permitted calls. -/
theorem ranged_reached (bodies : ResumeBodies) (replies : ReplyRanged)
    (fields : ∀ {h s}, Reached installed h s → ∃ w, Invariant installed h s w ∧ MachineInv s)
    {h s} (reach : Reached installed h s) (calls : Contracts.Attempt.PermittedCalls installed h) :
    Ranged s.external := by
  induction reach with
  | boot _ loaded => exact ranged_boot loaded
  | @snoc h s d u es prior step ih =>
    obtain ⟨w, inv, mi⟩ := fields prior
    exact ranged_step bodies replies inv mi
      (fun c call => calls _ (List.mem_append_right _ (List.mem_singleton_self _)) c call) step
      (ih (fun e mem => calls e (List.mem_append_left _ mem)))

end ProvableZdr.Gate.Proof.KfSigkill
