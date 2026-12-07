import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ChildNoReturn
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhaseHistory

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames

/-- `SetupResumes`, with all premises discharged: `ChildPhases` is
`TaskPhases.childPhases`. -/
theorem setup_resumes_closed : Sub.ChildExec.Pipes.SetupResumes :=
  setup_resumes fun inv other row => Sub.KfFields.TaskPhases.childPhases inv other row

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
