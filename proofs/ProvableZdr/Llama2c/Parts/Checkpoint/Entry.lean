import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSuffix
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FreadObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FseekObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.FtellObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.OpenObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapObligations
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopen
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytes
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopen
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenNull
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFread
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseek
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtell
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFclose
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpen
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpenFail
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmap
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut
import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenNullExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtellExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseExtra
import ProvableZdr.Llama2c.Parts.Checkpoint.AtFopenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFreadSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFseekSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFtellSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFcloseSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterOpenSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmapSentinels
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenPathApart
import ProvableZdr.Llama2c.Parts.Checkpoint.AfterFopenMalloc
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenNoLockfile
import ProvableZdr.Llama2c.Parts.Checkpoint.OfKeptBytesGlobal
import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueEntry
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenEntry
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry
import ProvableZdr.Llama2c.Parts.Checkpoint.TellEntry
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapEntry

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint.CheckpointHandoffs
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderFrame ReaderPhase)
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointEntryStages

/-- Carry the per-call handoffs to a framed Concrete.weights continuation from a reached checkpoint.
    Composed from the stage continuations `checkpointPrologueEntry` through
    `checkpointMmapEntry` (`CheckpointEntryStages`), the diagnostic exits
    `checkpointExitB24` through `checkpointExitB29` (`diagnosticContinues`) and the
    site coverage at the cut. -/
theorem checkpointEntry :
  ∀ (l : Launch)
    (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l)
    (device : PipeDevice l)
    (sites : ∀ ds, SiteBoundary l .checkpoint ds → (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds),
  ∀ h : CheckpointReadHandoffs l room words device,
      ∀ ds H, CutState l .checkpoint ds H → Here Concrete.carry l .checkpoint (atPrefix l ds) →
      (Ladder.trace P l.initial ds).ending = .exhausted →
      ∃ (x : LinuxUserProofs.VM.State image) (t : Thread KernelData), x.machine = atPrefix l ds ∧
        Agrees instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid ∧
        FramedToCut l .weights (Here Concrete.carry l .weights) ds x ((Llama2c.ReadCheckpoint.CheckpointSuffix.framedSuffix l room words device sites) h) := by
  intro l room words device sites h ds H cut here ex
  let rules : LocalRules := {
    checkpointFopenObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointFopenObligations
    checkpointFcloseObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointFcloseObligations
    checkpointFreadObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointFreadObligations
    checkpointFseekObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointFseekObligations
    checkpointFtellObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointFtellObligations
    checkpointOpenObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointOpenObligations
    checkpointMmapObligations := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointMmapObligations
    atFopen := @ProvableZdr.Llama2c.Parts.Checkpoint.atFopen
    ofKeptBytes := @ProvableZdr.Llama2c.Parts.Checkpoint.ofKeptBytes
    afterFopen := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopen
    afterFopenNull := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopenNull
    afterFread := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFread
    afterFseek := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFseek
    afterFtell := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFtell
    afterFclose := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFclose
    afterOpen := @ProvableZdr.Llama2c.Parts.Checkpoint.afterOpen
    afterOpenFail := @ProvableZdr.Llama2c.Parts.Checkpoint.afterOpenFail
    afterMmap := @ProvableZdr.Llama2c.Parts.Checkpoint.afterMmap
    checkpointMapperCut := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointMapperCut
    checkpointNoLockfile := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointNoLockfile
    checkpointFopenNoLockfile := @ProvableZdr.Llama2c.Parts.Checkpoint.checkpointFopenNoLockfile
    atFopenExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.atFopenExtra
    ofKeptBytesExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.ofKeptBytesExtra
    afterFopenExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopenExtra
    afterFopenNullExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopenNullExtra
    afterFreadExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFreadExtra
    afterFseekExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFseekExtra
    afterFtellExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFtellExtra
    afterFcloseExtra := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFcloseExtra
    afterFopenPathApart := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopenPathApart
    afterFopenMalloc := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopenMalloc
    ofKeptBytesGlobal := @ProvableZdr.Llama2c.Parts.Checkpoint.ofKeptBytesGlobal
    atFopenSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.atFopenSentinels
    ofKeptBytesSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.ofKeptBytesSentinels
    afterFopenSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFopenSentinels
    afterFreadSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFreadSentinels
    afterFseekSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFseekSentinels
    afterFtellSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFtellSentinels
    afterFcloseSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterFcloseSentinels
    afterOpenSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterOpenSentinels
    afterMmapSentinels := @ProvableZdr.Llama2c.Parts.Checkpoint.afterMmapSentinels
  }
  let D := h.diagOrdBudget
  have mapped := checkpointMmapEntry rules l D (diagnosticContinues h 27)
  have reopened := checkpointReopenEntry rules l D mapped (diagnosticContinues h 29)
  have closed := checkpointCloseEntry rules l D reopened
  have classifier := checkpointTellEntry rules l D closed (diagnosticContinues h 24)
  have magic := checkpointConfigEntry rules l D classifier (diagnosticContinues h 24)
  have atOpen := checkpointFopenEntry rules l D magic (diagnosticContinues h 25)
  obtain ⟨x, t, ⟨machine, agree, running, only⟩, game⟩ :=
    checkpointPrologueEntry rules l D atOpen ds H cut here ex
  exact ⟨x, t, machine, agree, running, only, framedOfGame game (sites ds ⟨here, H, cut⟩ ex)⟩

end ProvableZdr.Llama2c.Parts.Checkpoint
