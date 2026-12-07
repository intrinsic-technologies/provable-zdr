import LinuxUserProofs.Generated.Unary
import ProvableZdr.Gate.Proof.Files.GeneratedFrame

/-! The generated step's unary platform frame (`Files.GeneratedPlatformFrame`), from the
diagonal generated step theorem at the LinuxUser profile
(`LinuxUserProofs.Generated.generated_platform_frame`). -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

theorem generatedPlatformFrame : ProvableZdr.Gate.Proof.Files.GeneratedPlatformFrame :=
  fun s u tsc fault step =>
    let frame := LinuxUserProofs.Generated.generated_platform_frame s u tsc fault step
    ⟨frame.changes, frame.cursor⟩

end ProvableZdr.Gate.FrameProofs

