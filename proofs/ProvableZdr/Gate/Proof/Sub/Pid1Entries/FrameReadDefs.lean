import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Parts

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- The pending or returned read at one concrete kernel edge. -/
def ReadEdgeAt (h : List Edge) (s : KernelState) (d : Decision) (u : KernelState)
    (es : List Event) : Prop :=
  ∀ {c task entry h0 s0 w0},
    (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    Trail h0 s0 w0 h s →
    Trail h0 s0 w0 (h ++ [⟨s, d, u, es⟩]) u ∧
    (HeaderPending h0 h entry.context →
      (∀ task', u.external.task? pid1 = some task' → Coverage.Carries task'.phase entry →
        HeaderPending h0 (h ++ [⟨s, d, u, es⟩]) entry.context) ∧
      (∀ v, Control.scrubContext u = some (entry.complete v) →
        HeaderRet h0 (h ++ [⟨s, d, u, es⟩]) u (entry.complete v))) ∧
    (BodyPending h0 h entry.context →
      (∀ task', u.external.task? pid1 = some task' → Coverage.Carries task'.phase entry →
        BodyPending h0 (h ++ [⟨s, d, u, es⟩]) entry.context) ∧
      (∀ v, Control.scrubContext u = some (entry.complete v) →
        BodyRet h0 (h ++ [⟨s, d, u, es⟩]) u (entry.complete v)))

end ProvableZdr.Gate.Proof.Pid1Entries
