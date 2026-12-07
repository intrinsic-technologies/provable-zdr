import ProvableZdr.Gate.Contracts.Boot.Emission
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Common

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser

/-- The observations of a boot call before the successor cuts are supplied. -/
def BootCallObservation (h : List Edge) (e : Edge) (c : Call) : Prop :=
  NoEmission h e.before e.decision e.after e.events ∨
    (SocketAction h e c ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)

/-- Observations of a pending call in one of the seven socket wrapper chains. -/
def BootSocketReplyObservation : Prop :=
  ∀ {h s w answers u es c} {call : KernelData.PendingSyscall s.external pid1},
    Carried h s w (.reply answers) u es call.task call.entry → callers h ∈ socketChains →
    s.external.pendingSyscall? pid1 = some call →
    (Edge.mk s (.reply answers) u es).call = some c → c.tid = pid1 →
    BootCallObservation h ⟨s, .reply answers, u, es⟩ c

/-- Observations of a blocked call in one of the socket wrapper chains. -/
def BootSocketResumeObservation : Prop :=
  ∀ {h s w answers u es c task entry wait},
    Carried h s w (.resume pid1 answers) u es task entry → callers h ∈ socketChains →
    task.phase = .blocked entry wait → s.external.current ≠ some pid1 →
    (Edge.mk s (.resume pid1 answers) u es).call = some c → c.tid = pid1 →
    BootCallObservation h ⟨s, .resume pid1 answers, u, es⟩ c

end ProvableZdr.Gate.Proof.Boot
