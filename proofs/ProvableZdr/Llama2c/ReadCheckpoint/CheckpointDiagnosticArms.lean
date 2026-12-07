import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLiteralExit
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatterLanding

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Musl.Stdio Llama2c.Main.Exit ProvableZdr.Llama2c.RunState.Machine

/-- The conclusion of the reader's diagnosticExit field at ordinary budget D.
    Both conjuncts refer to the same VM state and exhausted decision prefix. -/
abbrev CheckpointDiagnosticFinish (l : Launch) (D : Nat) (ds : List Decision) (x : LinuxUserProofs.VM.State image) : Prop :=
  (IndexedToCut l .weights (Here Concrete.carry l .weights) ds x.machine (D + armedCount l.initial.external) ∧
    ∃ F : CallerFrame l instrs (Here Concrete.carry l .weights), F.holds x ∧ F.expiryBudget ≤ D + armedCount l.initial.external) ∧
  ExpiryContinuation l (Here Concrete.carry l .weights) x.machine (D + armedCount x.machine.external)

/-- All five short fread item counts enter the same status-one shutdown. -/
theorem checkpointShortFramed {l : Launch} (words : ShutdownWords l) (device : PipeDevice l)
    {v k ds x base} (fit : 165 ≤ base)
    (entry : DiagnosticEntry l 24 (Fn.read_checkpoint.b24 place_read_checkpoint) v x.machine)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (atX : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block 24 (Fn.read_checkpoint.b24 place_read_checkpoint) v k []))
    (only : OnlyTask x.machine l.tid) (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) :
    CheckpointDiagnosticFinish l (base + armedCount l.initial.external) ds x := by
  cases entry with
  | b24 fp common table separate => exact checkpointB24Exit words device fit common table separate ex atX ag run only phys kf

/-- The mmap and reopen diagnostics each write thirteen bytes before exit. -/
theorem checkpointLiteralFramed {l : Launch} {b body msg pc} (site : CheckpointLiteral b body msg pc)
    (words : ShutdownWords l) (device : PipeDevice l) {v k ds x base} (fit : 336 ≤ base)
    (entry : DiagnosticEntry l b body v x.machine)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) (atX : atPrefix l ds = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (ReadCheckpoint.block b body v k []))
    (only : OnlyTask x.machine l.tid) (phys : Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine)
    (kf : KernelFacts l x.machine) :
    CheckpointDiagnosticFinish l (base + armedCount l.initial.external) ds x := by
  apply terminalGameToFramedToCut (K:=336) device _ atX kf.armedBound fit
  cases site with
  | mmap =>
    cases entry with
    | b27 common data literal => exact checkpointLiteralExit .mmap words device ⟨ds,ex,atX⟩ common data literal ag run only phys.1 phys.2 kf
  | reopen =>
    cases entry with
    | b29 common data literal => exact checkpointLiteralExit .reopen words device ⟨ds,ex,atX⟩ common data literal ag run only phys.1 phys.2 kf

end ProvableZdr.Llama2c.ReadCheckpoint
