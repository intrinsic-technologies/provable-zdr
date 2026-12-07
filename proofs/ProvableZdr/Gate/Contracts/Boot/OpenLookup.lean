import ProvableZdr.Gate.Contracts.Boot.NsmPath
import ProvableZdr.Gate.Contracts.Boot.OpenPrepare
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem init_environment {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s) :
    s.external.hostFacts.nsmMinor = cfg.host.nsmMinor ∧
    s.external.hostFacts.fileIdentitiesMapped = .known true ∧
    ∃ t, s.external.task? pid1 = some t ∧ t.credentials = Credentials.initCred := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build loaded
  refine ⟨rfl, rfl, _, rfl, ?_⟩
  change {Credentials.initCred with capabilities := (Credentials.initCred.capabilities.set Capability.sysRawio Credentials.initCred.capabilities.sysRawio)} = Credentials.initCred
  decide +kernel

/-- Every successful load installs the supplied NSM minor, mapped file identities
and PID 1's initial credentials. -/
theorem loaded_open_environment {b s} (loaded : sBoot installed gateElf b = some s) :
    s.external.hostFacts.nsmMinor = some b.minor ∧
    s.external.hostFacts.fileIdentitiesMapped = .known true ∧
    ∃ t, s.external.task? pid1 = some t ∧ t.credentials = Credentials.initCred := by
  unfold sBoot at loaded
  rw [Qemu.read_image] at loaded
  exact init_environment loaded

end ProvableZdr.Gate.Proof.Boot
