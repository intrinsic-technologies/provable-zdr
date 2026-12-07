import ProvableZdr.Gate.Proof.Sub.ChildExec.ReaderWalk

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser
open Sub.ExecIsolation.SetupFrames Sub.Pid1OpenSites.Launch

/-- The active preparation starts at launch and reaches the clock from its output allocation. -/
theorem prepareReaderWindow : LaunchStarting ∧ Sub.ExecIsolation.OutputToClock := by
  let p := Pid1Entries.mainStackPremises
  have starting : LaunchStarting := launchStarting_ofK Sub.MTruncate.ReqEntry.launchReqEntryArrival
    (fun inv => Sub.Kept.parts_of_inv inv) p.coverage p.onlyStart p.replyFrame p.resumeFrame
    p.liveFrames p.retAligned p.visibleKept p.machine Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen
  have fresh : Sub.PhaseWindows.LaunchFresh := launchFresh_ofK Sub.MTruncate.ReqEntry.launchReqEntryArrival
    (fun inv => Sub.Kept.parts_of_inv inv) p.coverage p.onlyStart p.replyFrame p.resumeFrame
    p.liveFrames p.retAligned p.visibleKept p.machine Crypto.aesGcmCertificate Crypto.LateCalls.gcmOpen
  exact ⟨starting,Sub.PhaseWindows.outputToClock fresh⟩

private theorem outputReaderAtFork (fds : Sub.Pid1OpenSites.Pid1FdsFrame) : Sub.ExecIsolation.Pid1ReadsAtFork := by
  obtain ⟨starting,window⟩ := prepareReaderWindow
  exact fun inv valid birth => Sub.ExecIsolation.pid1ReadsAtFork_of_window fds starting window inv valid birth

/-- The input bytes, the empty output queue and its reader persist through setup and exec.
The descriptor frame (`fds`) is a hypothesis. -/
theorem pipeSetup_of_frame (fds : Sub.Pid1OpenSites.Pid1FdsFrame) :
    Pipes.SetupFrames ∧ Pipes.SetupResumes ∧ Pipes.ExecPipeContents ∧ Pipes.Pid1ReadsSink := by
  have rows := Sub.CatalogFrames.catalogHandlerFrames
  exact ⟨setup_frames_closed (FootprintFrameReached.of_rows (Quiet.RowFrames.of_handlers rows))
      (Quiet.sealed_reached_final rows Quiet.Handlers.sealedFileRows) pid1SetupCalls,
    setup_resumes_closed, Sub.ExecIsolation.exec_pipe_contents, pid1ReadsSink_of_frame fds (outputReaderAtFork fds)⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
