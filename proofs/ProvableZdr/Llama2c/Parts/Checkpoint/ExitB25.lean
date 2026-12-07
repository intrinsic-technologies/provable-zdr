import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs
import ProvableZdr.Llama2c.Parts.CheckpointExits
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatWrite
import ProvableZdr.Llama2c.Parts.Checkpoint.ExitB24.Diagnostic

namespace ProvableZdr.Llama2c.Parts.Checkpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint.CheckpointHandoffs
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderFrame ReaderPhase ReaderBlockEntry ReaderExtra)

/-- Failed fopen formatted message and exit. -/
theorem checkpointExitB25 :
  ∀ (l : Launch)
    (room : HeapRoom Concrete.accounts l)
    (words : ShutdownWords l)
    (device : PipeDevice l)
    (v : Regs)
    (k : KernelData)
    (ds : List Decision)
    (x : LinuxUserProofs.VM.State image)
    (ds0 : List Decision)
    (H0 : HeapState),
  ReaderFrame l ds0 H0 .failedOpen ds x.machine →
          ReaderBlockEntry l ds0 v →
          v[22].get 1 = 0 →
          word v 5 = reg (atPrefix l ds0) .rdi →
          ReaderExtra l ds0 x.machine.external →
          (Ladder.trace P l.initial ds).ending = .exhausted →
          atPrefix l ds = x.machine →
          Agrees instrs.lifting x →
          Running x l.tid (Llama2c.ReadCheckpoint.block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v k []) →
          OnlyTask x.machine l.tid →
          CheckpointPhysical l x.machine →
          KernelFacts l x.machine →
          FramedToCut l .weights (Here Concrete.carry l .weights) ds x
            ((Parts.CheckpointExits.diagnosticBudget l room words device) + armedCount l.initial.external) ∧
          ExpiryContinuation l (Here Concrete.carry l .weights) x.machine
            ((Parts.CheckpointExits.diagnosticBudget l room words device) + armedCount x.machine.external) := by
  intro l room words device v k ds x ds0 H0 frame regs df pathEq extra ex atX ag run only phys kf
  exact checkpointFopenExit words device (base := 17197) (by decide)
    (ExitB24.b25Entry frame regs df pathEq extra) ex atX ag run only phys kf

end ProvableZdr.Llama2c.Parts.Checkpoint
