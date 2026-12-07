import ProvableZdr.Gate.Contracts.Cleanup.ReturnedChildEffect
import ProvableZdr.Gate.Contracts.Cleanup.RetryEmission

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls.Files

/-- Reached program-position and handler evidence for a cleanup return that
changes an observation. The wait cases distinguish the physical status copy
from a negative return. -/
inductive EmissionCut (h : List Edge) : Edge → Prop where
  | child {e} (returned : ChildReturn h e) : EmissionCut h e
  | openModel {s answers u es c} (seen : (Edge.mk s (.reply answers) u es).call = some c)
      (pid : c.tid = pid1) (nr : c.nr = 2) (ptr : c.args.arg1 = 0x4070ef)
      (flags : c.args.arg2 = 0x80201) (mode : (Open.Arguments.decode c.args).toRequest.mode = 0)
      (retry : (monAt installed h).session.phase ≠ .retryTruncate)
      (paused : (monAt installed h).session.phase ≠ .paused)
      (pipes : OverflowSeen h → NoGatePipes s ∧ NoGatePipes u) : EmissionCut h ⟨s,.reply answers,u,es⟩
  | retry {s answers u es} (packet : RetryExpiry ⟨s,.resume pid1 answers,u,es⟩)
      (phase : (monAt installed h).session.phase = .retryTruncate)
      (remaining : (monAt installed h).retryRemaining = 1000000000)
      (pipes : OverflowSeen h → NoGatePipes u) : EmissionCut h ⟨s,.resume pid1 answers,u,es⟩

/-- The measured address, flags, and masked mode determine the entire open
request, including its default directory descriptor. -/
theorem truncate_arguments {args : Syscalls.RawArguments}
    (ptr : args.arg1 = 0x4070ef) (flags : args.arg2 = 0x80201)
    (mode : (Open.Arguments.decode args).toRequest.mode = 0) :
    (Open.Arguments.decode args).toRequest = (Open.Arguments.mk 0x4070ef 0x80201 0).toRequest := by
  obtain ⟨path,bits,m,arg4,arg5,arg6⟩ := args
  dsimp only at ptr flags
  subst path bits
  change (Open.Request.mk _ _ _ _) = Open.Request.mk _ _ _ _
  exact congrArg (Open.Request.mk _ _ _) mode

end ProvableZdr.Gate.Proof.Cleanup
