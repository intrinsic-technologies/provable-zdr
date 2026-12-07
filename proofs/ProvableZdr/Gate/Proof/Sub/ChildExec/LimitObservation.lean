import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitMemory
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitSites

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

/-- A zero reply on the archived setup walk supplies the resource-limit Site.
Only the caller identity and its two physical words need to follow this
invocation through the shared wrapper. -/
theorem site_of_caller {tid p j} {e : Edge} (c : LimitCall)
    (frame : SetupFrame e.before tid p) (held : Holds rules tid p (.setup j) e.before)
    (caller : LimitCaller e.before tid c 0x447bb0)
    (bytes : taskBytes e.before tid 0x447bb0 (Syscalls.Prlimit64.encode (fixedLimit (value c))))
    {answers raw} (reply : e.decision = .reply answers) (seen : e.call = some ⟨tid,302,raw,some 0⟩) :
    Sub.KfFields.ExecLimits.Site tid e (c.resource.toNat,value c) := by
  obtain ⟨call,_,nr,args,_⟩ := Contracts.Attempt.call_reply reply seen
  change raw = Engine.syscallArguments call.entry.context at args
  have saved : taskResume? e.before tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pos := (pending_post .limit rfl held frame.saved.dupNumber call nr.symm).2.1
  change call.entry.returnPoint.rip.toNat = 0x400138 at pos
  obtain ⟨_,pid,resource,pointer⟩ := caller.arguments call pos
  have zero := (frame.path.limits _ saved).output (.inr ⟨rfl,pos⟩)
  refine ⟨answers,⟨tid,302,raw,some 0⟩,reply,seen,rfl,?_,?_,?_,?_,?_⟩
  · exact args ▸ pid
  · exact args ▸ congrArg BitVec.toNat resource
  · rw [args,pointer]; decide
  · exact args ▸ zero
  · rw [args,pointer]; exact memory_of_pair c bytes

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
