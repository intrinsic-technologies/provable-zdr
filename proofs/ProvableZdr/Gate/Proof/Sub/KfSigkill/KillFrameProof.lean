import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillEdges
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillResume
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # `KillFrame` by decision

Run, network, trigger, external reap and schedule edges are in `KillEdges.lean`, resume edges in
`KillResume.lean`. Reply edges (`ReplyKill`) are the one case still taken as a premise. The
schedule edge reads the child's SIGKILL disposition, the carried `SigkillDfl` at the source. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The carried disposition fact at the child's group. -/
theorem killDefault_of_dfl {k : KernelData} {t : Tid} (dfl : SigkillDfl k) : KillDefault k t :=
  fun p hit => dfl _ p hit

/-- A reply edge from a held source is a `KillStep` for a present non-engine child. -/
def ReplyKill : Prop :=
  ∀ {h s w answers u es tid}, Invariant installed h s w → Held h s → (∀ e ∈ h, MachineInv e.before) →
    SigkillDfl s.external →
    tid ≠ pid1 → (s.external.task? tid).isSome = true → childExecutable s tid ≠ some 4 →
    Engine.step P s (.reply answers) = .next u es → KillStep ⟨s,.reply answers,u,es⟩ tid

/-- A resume edge from a held source is a `KillStep` for a present non-engine child. -/
def ResumeKill : Prop :=
  ∀ {h s w t a u es tid}, Invariant installed h s w → Held h s → (∀ e ∈ h, MachineInv e.before) →
    SigkillDfl s.external →
    tid ≠ pid1 → (s.external.task? tid).isSome = true → childExecutable s tid ≠ some 4 →
    Engine.step P s (.resume t a) = .next u es → KillStep ⟨s,.resume t a,u,es⟩ tid

theorem killFrame_of (reply : ReplyKill) (resume : ResumeKill) : KillFrame := by
  intro h s w d u es tid inv held archive dfl other present gate step
  cases d with
  | run i => exact run_killStep held step
  | schedule t => exact schedule_killStep held present (killDefault_of_dfl dfl) step
  | resume t a => exact resume inv held archive dfl other present gate step
  | network id ev => exact network_killStep step
  | reply a => exact reply inv held archive dfl other present gate step
  | trigger id a => exact trigger_killStep held step
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact reapExternal_killStep held step

theorem resumeKill : ResumeKill :=
  fun _ held _ _ _ _ _ step => resume_killStep held step

/-- `KillFrame` from the reply edges. -/
theorem killFrame_of_reply (reply : ReplyKill) : KillFrame :=
  killFrame_of reply resumeKill

end ProvableZdr.Gate.Proof.KfSigkill
