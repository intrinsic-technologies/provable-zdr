import ProvableZdr.Llama2c.Parts.Checkpoint.AfterMmap
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapProvenance
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Extra
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Here
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Locals
import ProvableZdr.Llama2c.Parts.Checkpoint.MapperCut.Saved

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86Proofs LinuxUser LinuxUserProofs Composition Concrete
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.CheckpointReadObligations

/-- Select the heap of this prefix together with its initialization state,
    stdio exit table and tokenizer pathname in main's coordinates. -/
theorem checkpointMapperFiles {l ds0 H0 ds s} (frame : ReaderFrame l ds0 H0 .mapped ds s)
    (current : s.external.current = some l.tid) :
    ∃ H, HeapAt l ds H ∧ BudgetAt l .weights H ∧ H.ctx.initDone ≠ 0 ∧
      Concrete.StdioInv l s H ∧ Llama2c.Main.Exit.ExitFileTable [] s.external ∧
      CheckpointFiles l H s (readerSp l ds0 + 24) :=
  MapperCut.files frame current

/-- The mapped reader prefix provides the concrete weights cut and its boundary. -/
theorem checkpointMapperCut {l : Composition.Launch} :
    Llama2c.ReadCheckpoint.CheckpointReadObligations.checkpointMapperCutType l := by
  intro ds0 H0 aM vM kM cM oM rsM c t ds x frame preM postM _ config fdWord dataWord
    lengthWord args mmapOk foreign tree space callSp sentinels retWord source reads tidWord fsdf
    _ _ gs control enter agrees running _
  obtain ⟨H, atH, budget, initialized, stdio, table, files⟩ := checkpointMapperFiles frame running.current
  have inv : Mallocng.HeapInv (heapEnv l) x.machine.external H := frame.at_ ▸ atH.inv
  have provenance := checkpointMapperProvenance preM.2 (checkpointMmapTimerPost postM)
    mmapOk foreign (tree.trans frame.kernel.fileSystem.symm) space inv
  have e := MapperCut.entry (c:=c) enter agrees running
  have sp := e.rsp.symm.trans callSp
  have main := MapperCut.locals frame inv initialized reads stdio table sentinels source fsdf
  have slot := MapperCut.slot frame sp main files (e.rcx.symm.trans args.2.2.2) fdWord lengthWord
    (by dsimp only; rw [dataWord]; exact provenance) gs control
  exact MapperCut.boundary frame agrees running e retWord atH budget initialized stdio
    (MapperCut.savedFrame frame sp (e.rdi.symm.trans args.1) (e.rsi.symm.trans args.2.1)
      (by rw [dataWord]; exact e.rdx.symm.trans args.2.2.1))
    (MapperCut.extra frame sp config slot) reads tidWord

end ProvableZdr.Llama2c.Parts.Checkpoint
