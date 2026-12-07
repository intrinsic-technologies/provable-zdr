import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerLifetime

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser

/-- The per-edge child image frame, on reply, resume, run, schedule, network, trigger and
external reap edges. -/
def ImageStepFrame : Prop :=
  ∀ {h s w d u es tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    Engine.step P s d = .next u es →
    (∀ c n, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) →
    Extra.ChildTrack.ImageStep ⟨s,d,u,es⟩ tid

end ProvableZdr.Gate.Proof.Sub.ChildExec
