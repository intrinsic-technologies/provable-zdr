import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CloseLast
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeAlloc

/-! # `WriteKept` and `PrepareLastWriter`

The input write's reply changes the open-file table only by `mapEpolls` and keeps the descriptor
tables (`pipe_write_reply_step_files`), so it adds no pipe description. With `pipeAllocSole` and
`closeLast` this gives `PrepareLastWriter` from the source facts and the statement of the named
leaf `openPipeLive`. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open Pid1OpenSites.Launch

/-- **`WriteKept`**. -/
theorem writeKept : WriteKept := by
  intro h s w u es answers id0 fd0 count inv mi pend step
  obtain ⟨⟨g, files⟩, tables⟩ := Proof.Launch.pipe_write_reply_step_files inv mi pend step
  refine ⟨fun id f got pipe => ?_, tables⟩
  obtain ⟨p, target⟩ := pipe
  rw [files] at got
  exact mapEpolls_pipe got target

/-- **`PrepareLastWriter`** from the source facts and `openPipeLive`'s statement. -/
theorem prepareLastWriter_of_live (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (starting : LaunchStarting) (fresh : PrepareHeaderFresh) (live : OpenPipesLive) :
    PrepareLastWriter :=
  prepareLastWriter_of_steps source starting fresh (pipeAllocSole live) writeKept

/-- **`PreClockCalls`** with room, open input and the last writer discharged. -/
theorem preClockCalls_of_live (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (low : LowPagesClearStep) (next : MachineInvStep) (starting : LaunchStarting)
    (header : PrepareHeaderFresh) (live : OpenPipesLive) : PreClockCalls :=
  preClockCalls_of_count source low next starting header
    (prepareLastWriter_of_live source starting header live)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
