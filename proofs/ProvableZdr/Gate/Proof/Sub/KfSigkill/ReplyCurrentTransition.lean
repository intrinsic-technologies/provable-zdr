import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentLive
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReplyCurrentHandlers
import ProvableZdr.Gate.Proof.Sub.KfSigkill.Transition

/-! # `Frame.sigkillProvenance.replyCurrent`

A reply with a current task is a transition of the retained child `tid`:

* the process domain's one child is `tid` (`continuous_child_of_domain`);
* PID 1's SIGKILL of the live child: `liveKill_of`;
* the child's exit stages: `exitKill_of`;
* a child start: inside `reply_current_of`;
* every other observed handler: `handlerKill_of`, whose events side is the hypothesis
  `HandlerExitFree` (no handler other than `exit_group` emits an exit event).

The source facts `inv`, `mi` come from the leaf's `faithful_fields reach`, and `bounds` as in
`Frame.sigkillProvenance.scheduleOther`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- The domain's child is the continuous fork's child. -/
theorem facts_of_fork {h : List Edge} {s : KernelState} {tid : Tid} (mi : MachineInv s)
    (reach : Reached installed h s) (bounds : ∀ q, ContinuousFork h q → 1 < q.val)
    (fork : ContinuousFork h tid) : Procs.Facts s.external (some tid) := by
  have present := continuous_present reach fork
  obtain ⟨child, facts⟩ := mi.procs
  cases child with
  | none =>
    exfalso
    have mem : tid.toProcessId ∈ s.external.processes := by
      change (s.external.processes.get? tid.toProcessId).isSome = true at present
      simpa using present
    rcases facts.domain.group _ mem with init | none_
    · have val := congrArg ProcessId.val init
      change tid.val = 1 at val
      have := bounds tid fork
      omega
    · cases none_
  | some c =>
    obtain rfl := continuous_child_of_domain facts.domain bounds tid fork present
    exact facts

/-- `Frame.sigkillProvenance.replyCurrent` (the leaf's hypotheses, with `inv`, `mi` from
`faithful_fields reach` and `bounds` as in `scheduleOther`), given `HandlerExitFree`. -/
theorem reply_current_transition (exitFree : HandlerExitFree) (hist : List Edge) (s u : KernelState)
    (es : List Event) (tid : Tid) (p : Process) {w : Cursor}
    (inv : Invariant installed hist s w) (mi : MachineInv s)
    (bounds : ∀ q, ContinuousFork hist q → 1 < q.val)
    (fork : ContinuousFork hist tid)
    (answers : List Syscalls.Answer) (reach : Reached installed hist s)
    (step : Engine.step P s (Decision.reply answers) = Step.Result.next u es)
    (allowed : ∀ (c : Call), (Edge.mk s (Decision.reply answers) u es).call = some c →
      permittedCall installed (Edge.mk s (Decision.reply answers) u es) c)
    (retained : u.external.process? tid.toProcessId = some p) (owner : Tid)
    (current : s.external.current = some owner) :
    ChildKillTransition tid (Edge.mk s (Decision.reply answers) u es) := by
  have facts := facts_of_fork mi reach bounds fork
  have big := bounds tid fork
  have outside : tid.toProcessId ≠ .namespaceInit := by
    intro eq; have same := congrArg ProcessId.val eq; change tid.val = 1 at same; omega
  exact reply_current_of inv mi step retained current
    (handlerKill_of exitFree inv mi facts big (continuous_present reach fork))
    (liveKill_of inv mi facts.domain facts.leaders step)
    (exitKill_of mi facts outside)

end ProvableZdr.Gate.Proof.KfSigkill
