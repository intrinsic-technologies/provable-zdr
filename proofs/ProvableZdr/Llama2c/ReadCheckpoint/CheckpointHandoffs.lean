import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadField
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng

open X86.Machine LinuxUser.Syscalls Spec.Llama2c Img Musl.Stdio Musl.Stdio.Interior Llama2c.Calls
open Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader Llama2c.ReadCheckpoint.CheckpointClosure
open Mallocng.ScratchDepth Mallocng.ScratchDepth.Interior

/-- Interface of the pending reader walk at the verified checkpoint pin. -/
abbrev FramedToCut (l : Launch) (dest : Cut) (stop : KernelState → Prop)
    (ds : List Decision) (x : LinuxUserProofs.VM.State image) (budget : Nat) : Prop :=
  IndexedToCut l dest stop ds x.machine budget ∧
    ∃ F : CallerFrame l instrs stop, F.holds x ∧ F.expiryBudget ≤ budget

abbrev CheckpointPhysical (l : Launch) : KernelState → Prop :=
  fun s => Spec.Llama2c.Safe l.initial s l.tid l.ports ∧ PipeFrame l s

open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations (ReaderPhase ReaderFrame ReaderBlockEntry ReaderExtra)

/-- A diagnostic exit block of `read_checkpoint`, entered with registers `v` and
    store `k`, with the facts the chain has on each edge into it:
    * every block: `ReaderBlockEntry` (RSP `sp0 - 88`, FS base);
    * `b24` (short `fread`): the FILE's read window is consumed
      (`TimerItem.shortConsumed` on the short-read edge);
    * `b25`, `b27`, `b29`: DF clear;
    * `b25` (`fopen` NULL): RBP holds the reader's entry path pointer, and
      `ReaderExtra` (the path word is still readable and unchanged). -/
inductive DiagnosticBlock (l : Launch) (ds0 : List Decision) (v : Regs) (k : KernelData) :
    Nat → Body KernelData → ReaderPhase → Prop where
  | b24 (fp : BitVec 64) (H : HeapState) (regs : ReaderBlockEntry l ds0 v)
      (consumed : Musl.Stdio.ExitFile.consumed k fp) :
      DiagnosticBlock l ds0 v k 24 (Fn.read_checkpoint.b24 place_read_checkpoint) (.fileOpen fp H)
  | b25 (regs : ReaderBlockEntry l ds0 v) (df : v[22].get 1 = 0)
      (path : word v 5 = reg (atPrefix l ds0) .rdi) (extra : ReaderExtra l ds0 k) :
      DiagnosticBlock l ds0 v k 25 (Fn.read_checkpoint.b25 place_read_checkpoint) .failedOpen
  | b27 (regs : ReaderBlockEntry l ds0 v) (df : v[22].get 1 = 0) :
      DiagnosticBlock l ds0 v k 27 (Fn.read_checkpoint.b27 place_read_checkpoint) .mapped
  | b29 (regs : ReaderBlockEntry l ds0 v) (df : v[22].get 1 = 0) :
      DiagnosticBlock l ds0 v k 29 (Fn.read_checkpoint.b29 place_read_checkpoint) .closed

structure CheckpointReadHandoffs (l : Launch)
    (room : HeapRoom Concrete.accounts l) (words : ShutdownWords l)
    (device : PipeDevice l) : Type where
  checkpointFopenObligations : CheckpointReadObligations.checkpointFopenObligationsType l
  checkpointFcloseObligations : CheckpointReadObligations.checkpointFcloseObligationsType l
  checkpointFreadObligations : CheckpointReadObligations.checkpointFreadObligationsType l
  checkpointFseekObligations : CheckpointReadObligations.checkpointFseekObligationsType l
  checkpointFtellObligations : CheckpointReadObligations.checkpointFtellObligationsType l
  checkpointOpenObligations : CheckpointReadObligations.checkpointOpenObligationsType l
  checkpointMmapObligations : CheckpointReadObligations.checkpointMmapObligationsType l
  atFopen : CheckpointReadObligations.atFopenType l
  ofKeptBytes : CheckpointReadObligations.ofKeptBytesType l
  afterFopen : CheckpointReadObligations.afterFopenType l
  afterFopenNull : CheckpointReadObligations.afterFopenNullType l
  afterFread : CheckpointReadObligations.afterFreadType l
  afterFseek : CheckpointReadObligations.afterFseekType l
  afterFtell : CheckpointReadObligations.afterFtellType l
  afterFclose : CheckpointReadObligations.afterFcloseType l
  afterOpen : CheckpointReadObligations.afterOpenType l
  afterOpenFail : CheckpointReadObligations.afterOpenFailType l
  afterMmap : CheckpointReadObligations.afterMmapType l
  checkpointMapperCut : CheckpointReadObligations.checkpointMapperCutType l
  checkpointNoLockfile : CheckpointReadObligations.checkpointNoLockfileType l
  atFopenExtra : CheckpointReadObligations.atFopenExtraType l
  ofKeptBytesExtra : CheckpointReadObligations.ofKeptBytesExtraType l
  afterFopenExtra : CheckpointReadObligations.afterFopenExtraType l
  afterFopenNullExtra : CheckpointReadObligations.afterFopenNullExtraType l
  afterFreadExtra : CheckpointReadObligations.afterFreadExtraType l
  afterFseekExtra : CheckpointReadObligations.afterFseekExtraType l
  afterFtellExtra : CheckpointReadObligations.afterFtellExtraType l
  afterFcloseExtra : CheckpointReadObligations.afterFcloseExtraType l
  atFopenSentinels : CheckpointReadObligations.atFopenSentinelsType l
  ofKeptBytesSentinels : CheckpointReadObligations.ofKeptBytesSentinelsType l
  afterFopenSentinels : CheckpointReadObligations.afterFopenSentinelsType l
  afterFreadSentinels : CheckpointReadObligations.afterFreadSentinelsType l
  afterFseekSentinels : CheckpointReadObligations.afterFseekSentinelsType l
  afterFtellSentinels : CheckpointReadObligations.afterFtellSentinelsType l
  afterFcloseSentinels : CheckpointReadObligations.afterFcloseSentinelsType l
  afterOpenSentinels : CheckpointReadObligations.afterOpenSentinelsType l
  afterMmapSentinels : CheckpointReadObligations.afterMmapSentinelsType l
  diagOrdBudget : Nat
  diagnosticExit : ∀ {b : Nat} {body : Body KernelData} {v : Regs} {k : KernelData}
    {ds : List Decision} {x : LinuxUserProofs.VM.State image} {ds0 H0 ph},
    DiagnosticBlock l ds0 v x.machine.external b body ph → ReaderFrame l ds0 H0 ph ds x.machine →
    (Ladder.trace P l.initial ds).ending = .exhausted →
    atPrefix l ds = x.machine →
    Agrees instrs.lifting x →
    Running x l.tid (Llama2c.ReadCheckpoint.block b body v k []) →
    OnlyTask x.machine l.tid →
    CheckpointPhysical l x.machine →
    KernelFacts l x.machine →
    FramedToCut l .weights (Here Concrete.carry l .weights) ds x
      (diagOrdBudget + armedCount l.initial.external) ∧
    ExpiryContinuation l (Here Concrete.carry l .weights) x.machine
      (diagOrdBudget + armedCount x.machine.external)

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs
