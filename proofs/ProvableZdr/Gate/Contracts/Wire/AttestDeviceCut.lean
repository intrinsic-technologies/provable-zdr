import ProvableZdr.Gate.Contracts.Wire.AttestDeviceObservation
import ProvableZdr.Gate.Proof.ReplyResult
import ProvableZdr.Gate.Proof.LowPageFrame
import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Any driver reply that records the submitted bytes and only changes the
backing store retains the low pages. Its result may be a copy error. -/
def AttestSubmittedDriver (s : KernelState) (answers : List Answer) : Prop :=
  ∀ request, (∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!) →
    (∀ rest : List Answer, (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some request,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) →
    ∃ value backing, (Nsm.ioctl Nsm.NSM_IOCTL_RAW 0x447a50).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩ =
      .ok (value,⟨{s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request,backing},[],[],some [],Engine.cpuInfo P⟩)

end ProvableZdr.Gate.Contracts.Wire
