import ProvableZdr.Spec.Gate.Projection
import LinuxUserProofs.Process.SignalPrefix
import LinuxUserProofs.Process.LaunchBytes
import LinuxUserProofs.Process.RetainedBacking
import LinuxUserProofs.Process.EngineProjection

/-! Downstream proof applications for the public gate observer. Compile this file in the
provable-zdr proofs environment with this lean-x86-proofs revision. -/

open LinuxUser LinuxUser.Loader ProvableZdr.Spec.Gate LinuxUserProofs.TwoProcessFrame
open LinuxUserProofs.EngineProjection

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

def gateSentKill (tid : Tid) (e : Edge) : Bool := e.call.any fun c =>
  c.tid == pid1 && c.nr == 62 && c.result == some 0 &&
  c.args.arg1 == BitVec.ofNat 64 tid.val && c.args.arg2 == BitVec.ofNat 64 Signal.SIGKILL

def childLive (tid : Tid) (s : KernelState) : Bool :=
  (s.external.task? tid).any (fun t => t.exitWork.isNone) &&
    (s.external.process? tid.toProcessId).any (fun p =>
      p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)

/-- Applies directly to either a cleanup kill or a deadline kill, including an unfinished suffix. -/
theorem cut_at_commit (tid : Tid) (before : List Edge) (e : Edge) (tail : List Edge)
    (quiet : ∀ x ∈ before, gateSentKill tid x = false) (hit : gateSentKill tid e = true)
    (live : childLive tid e.before = true) (p : Process)
    (found : e.after.external.process? tid.toProcessId = some p)
    (status : p.groupExit = some (.killed Signal.SIGKILL false)) :
    deadlinePrefix tid (before ++ e :: tail) = some before := by
  apply beforeSignalDelivery_immediate (gateSentKill tid) (fun x => childLive tid x.before) _ (fun x => childLive tid x.after)
    before e tail quiet hit live
  change (childLive tid e.before && ((((e.after.external.process? tid.toProcessId).any _) || _) || _)) = true
  simp [live, found, status]


end ProvableZdr.Gate.FrameProofs
