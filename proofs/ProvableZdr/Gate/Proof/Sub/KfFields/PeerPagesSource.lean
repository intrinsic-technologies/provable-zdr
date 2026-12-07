import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser

/-- The source record supplies the pending PID-1 syscall's write bounds.
The prefix proof carries both page allocation and peer exclusion through the
actual raw handler and its completion, including fork and exec. -/
theorem peerPages_reply_of_source {h s u es answers} (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es) : peerPages u.external := by
  have dataAtSource := src.extra.prefixData src.machine
  obtain ⟨kept,_⟩ := avoidRel_nonPid1Run (Q := Extra.ProtByte h) dataAtSource src.extra.noKvmDevice
    src.machine (fun _ eq => by cases eq) (fun _ call _ => src.extra.pid1Writes.reply call)
    (fun _ _ _ _ eq => by cases eq) step
  exact (kept.prefixData dataAtSource).peerPages

end ProvableZdr.Gate.Proof.Sub.KfFields
