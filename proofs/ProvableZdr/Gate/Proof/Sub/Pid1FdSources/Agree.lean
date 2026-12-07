import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger

/-! # PID 1's table agrees with its ledger, as a carried fact

`agreesAt` is `Sub.Pid1OpenSites.ledgerAt` stated through `SourceFacts.carried`: a boot case
(`agrees_boot`) and a step that reads only the source (`agrees_step` with the source
`MachineInv`). It can therefore be used inside the step of the history induction.

`frame : Pid1FdsFrame` is the frame of the replies and resumes that complete none of
PID 1's descriptor calls (`KernelFrame.pid1Fds_frame`), taken as an explicit hypothesis until it
lands. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser
open Sub.Pid1OpenSites

/-- At the source of every edge, PID 1's descriptor table agrees with its ledger. -/
theorem agreesAt (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Agrees (pid1FdLedger h) s :=
  SourceFacts.carried (X := fun h s => Agrees (pid1FdLedger h) s)
    (fun _ loaded => agrees_boot loaded)
    (fun {_ s _ d u es} inv src old step => agrees_step inv src.machine step
      (fun completed kind => frame inv src.machine step kind
        (noPid1FdCompletion_of_fdReply (e := ⟨s, d, u, es⟩) src.machine completed)) old)
    inv src

/-- Agreement at any source visited by the fork and pipe-allocation walks. -/
def SourceAgreement : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Agrees (pid1FdLedger h) s

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
