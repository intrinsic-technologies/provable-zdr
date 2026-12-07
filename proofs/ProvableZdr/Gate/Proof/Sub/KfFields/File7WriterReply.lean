import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInitHistory
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- PID 1's file-size limit and the host's file-identity setting survive every reply. -/
theorem file7_writer_limits_reply {h s w u a es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) : Files.writerLimits u.external = Files.writerLimits s.external := by
  obtain ⟨p,found,_⟩ := (Fields.Pid1.step_reply inv mi step).pid1Process.group
  have before := ExecLimits.init_reply inv mi step p.limits (by simp [found])
  obtain ⟨old,row,limits⟩ := Option.map_eq_some_iff.mp before
  simp only [Files.writerLimits, HostSettings.reply inv mi step, found, row, Option.bind_some, limits]

end ProvableZdr.Gate.Proof.Sub.KfFields
