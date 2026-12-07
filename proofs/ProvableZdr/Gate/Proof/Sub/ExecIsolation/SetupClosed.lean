import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupResumes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.NoBlockedClose
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupCloses
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecPipes
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.SetupPipes
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.FootprintReached
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ReadsAtFork

/-!
# Setup statements, with the proved parts plugged in

`SetupFrames` with `Pid1NoBlockedClose` proved (`pid1NoBlockedClose`), and `SetupResumes` closed
from `ChildNoReturn` (`setup_resumes`) and `TaskPhases.childPhases`. `Pid1SetupCalls` is
`pid1SetupCalls_of` (a private copy, `pid1SetupCallsOf`) and
`Pid1ReadsSink` is `pid1ReadsSink_of_sites`; `pipes_leaves` gathers the four
inputs of `Sub.ChildExec.Pipes.pipeEvidence_of` from external leaf premises:
* `FootprintFrameReached` (shared `Quiet.FootprintFrameReached`); `pipes_leaves_rows`
  takes it from the catalog rows `Quiet.RowFrames` (`catalog_pipes` outside rows 9/16/62, the
  files/open/kvm rows, or `CatalogHandlerFrames`);
* `Quiet.FilePagesSealed` at reached states;
* `Pid1SetupSite`; `ChildStepHiddenParentFrame` (explicit hypothesis);
  `LaunchActive`, `PostForkNumbers`, `MarkerReadSite`, `OutputReadSite`;
* `Pid1FdsFrame`, `Pid1ReadsAtFork` (slot 4 at the fork; `pipes_leaves_rows` takes it from
  `pid1ReadsAtFork_of` and the premise `PrepCloseKeepsSink`), and `ParentCloseKeepsSink`
  (explicit premise).
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem setup_frames_closed (frame : FootprintFrameReached)
    (sealed : ∀ {h s w}, Invariant installed h s w → Quiet.FilePagesSealed s.external)
    (pid1Calls : Pid1SetupCalls) : Sub.ChildExec.Pipes.SetupFrames :=
  setup_frames frame sealed pid1Calls pid1NoBlockedClose

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.SetupFrames
