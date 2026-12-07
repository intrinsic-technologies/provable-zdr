import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeOutcome
import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyAll
import ProvableZdr.Gate.Proof.Sub.ParkedPid1.DescriptorFrame

namespace ProvableZdr.Gate.Proof.Quiet.Handlers

/-- The catalog retry bodies and reached PID-1 descriptor frame close the child's marker-write row. -/
theorem writeFills : Sub.PhaseWindows.WriteFills :=
  writeFills_of Sub.IoRetry.bodyFrames Sub.ParkedPid1.descriptorFrame

end ProvableZdr.Gate.Proof.Quiet.Handlers
