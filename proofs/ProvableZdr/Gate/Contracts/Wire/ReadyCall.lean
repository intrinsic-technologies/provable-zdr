import ProvableZdr.Gate.Contracts.Wire.ReadyPath
import ProvableZdr.Gate.Contracts.CallSetup.WrapperSolo
import ProvableZdr.Gate.Contracts.CallSetup.WrapperEntryPush

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86.Machine X86.Helpers X86Proofs X86.UserProcess

theorem solo_without_child {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (empty : outstandingChild h = none) : CryptoBridge.Solo pid1 s := by
  obtain ⟨task,found,phase⟩ := (Option.any_eq_true _ _).mp active.2
  have domain : ProcessDomain s.external none := empty ▸ inv.endpoint.refined.lifetime.domain
  exact ⟨active.1,⟨task,found,by cases h : task.phase <;> simp_all [Task.Phase.isUser]⟩,
    domain.onlyTask,domain.noExternalZombie inv.endpoint.pid1Process⟩

end ProvableZdr.Gate.Contracts.Wire
