import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.Proof.Invocation
import ProvableZdr.Gate.Proof.Crypto.Operation

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- Coverage starts on execution of a measured external CALL. The RAM machine
uses the release profile; each joint instruction allows arbitrary StepInputs. -/
structure ImageCertificate (im : CryptoImage) : Prop where
  /-- Certify the exact RAM supplied by the reached gate setup and its primitive run. -/
  onRam : letI := LinuxUserProofs.Platform.Profile.bindings 0
    ∀ (wrapper : CryptoBridge.Wrapper) (args : (Crypto.operation wrapper).1)
      {h} {e : Edge} {ret w} (r : X86.Machine.RamState) (v : Crypto.EntryView e.after r),
      let op := (Crypto.operation wrapper).2
      op.image = im → Reached installed h e.before → Endpoint installed h e.before w →
      CryptoCall im e ret →
      e.after.RIP.toNat = op.entry → op.callerLayout e → op.observed e.after args → Crypto.MachineReady r →
      op.valid r args → Crypto.Footprint v im → ∀ {fuel f}, Prelude.UniqueExecution r fuel f →
      ∃ c : CertifiedInvocation im e ret, c.ram = r

end ProvableZdr.Gate.Proof
