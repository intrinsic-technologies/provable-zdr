import ProvableZdr.Gate.Proof.Sub.ReplySite.WaitingAtCopy
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseDeadline
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseStack

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Every REP copy descends from the second store. Its sixteen bytes survive the
return through the seal and the caller, and no intervening edge reports a PID-1 syscall. -/
def DeadlineCopyOrigin : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400f2f →
    siteAt h s = .reply →
    ∃ (pre : List Edge) (e : Edge) (rest : List Edge) (v : Cursor) (i : StepInputs), h = pre ++ e :: rest ∧ Invariant installed pre e.before v ∧
      Control.selected e.before ∧ e.before.RIP = 0x403a88 ∧ e.decision = .run i ∧
      (∀ j < 16, Control.gateByte s (0x4510b0+j) = Control.gateByte e.after (0x4510b0+j)) ∧
      ∀ y ∈ e :: rest, ∀ c, y.call = some c → c.tid ≠ pid1

end ProvableZdr.Gate.Proof.Sub.SealSite
