import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSiteStages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHandoffs

/-! # Checkpoint reader: the framed continuation, stage by stage

`checkpointEntry` gives, at a reached `.checkpoint` cut, a framed continuation
to the `.weights` cut with budget `readerSuffix l D`. This module splits it at
the same physical handoffs as the site coverage `checkpointSites`
(`CheckpointSiteStages`):

    cut ─▶ fopen entry ─▶ fread (magic) ─▶ fread (classifier) ─▶ b16 ─▶ b17 ─▶ __mmap ─▶ mapper
                 └─▶ b25        └─▶ b24            └─▶ b24                   └─▶ b29   └─▶ b27

The currency at every handoff is `ReaderGame l b x`: a caller frame holding at
`x`, the game to the `.weights` cut, and an expiry continuation to it, with `b`
ordinary steps (`ReaderBudget`) plus the armed timers. It is what the
diagnostic exits already return (`CheckpointReadHandoffs.diagnosticExit`), so
the four fatal edges are covered here (`diagnosticContinues`). The site half of
`FramedToCut` (`SitesFrom`) comes from `checkpointSites` at the cut, so the stages only
build the game. Each stage `Continues l next b' → Continues l this b` is proved
separately (`checkpointPrologueEntry` through `checkpointMmapEntry`). -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls FileReader
open CheckpointReadObligations CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointHandoffs

/-- The reader's continuation from the VM state `x` with `b` ordinary steps:
    * a caller frame holding at `x` (for `FramedToCut`), with expiry room;
    * the game to the `.weights` cut, as `FramedToCut` measures it (the
      launch's initially armed timers);
    * an expiry continuation, measured with the timers armed at `x` (as the
      caller frames of the earlier stages need for their `quiet` clause). -/
def ReaderGame (l : Launch) (b : Nat) (x : LinuxUserProofs.VM.State image) : Prop :=
  (∃ F : CallerFrame l instrs (Here Concrete.carry l .weights),
      F.holds x ∧ F.expiryBudget ≤ b + armedCount l.initial.external) ∧
    ToCut l (Here Concrete.carry l .weights) x.machine (b + armedCount l.initial.external) ∧
    ExpiryContinuation l (Here Concrete.carry l .weights) x.machine (b + armedCount x.machine.external)

theorem ReaderGame.weaken {l : Launch} {b c : Nat} {x : LinuxUserProofs.VM.State image}
    (h : ReaderGame l b x) (le : b ≤ c) : ReaderGame l c x := by
  obtain ⟨⟨F, held, room⟩, game, I, n, live, bound⟩ := h
  exact ⟨⟨F, held, by omega⟩, game.weaken (by omega), I, n, live, by omega⟩

/-- Every state on the pin continues with `b` ordinary steps. -/
def Continues (l : Launch) (pin : StatePin) (b : Nat) : Prop :=
  ∀ ds x t, pin l ds x t → ReaderGame l b x

theorem Continues.weaken {l : Launch} {pin : StatePin} {b c : Nat}
    (h : Continues l pin b) (le : b ≤ c) : Continues l pin c :=
  fun ds x t at_ => (h ds x t at_).weaken le

/-- A diagnostic block entered on one of the four fatal edges, with the facts
    `CheckpointReadHandoffs.diagnosticExit` takes: the edge's `DiagnosticBlock`
    (RSP, FS; DF on `b25`/`b27`/`b29`; RBP = path and `ReaderExtra` on `b25`; the
    consumed read window on `b24`), stated on the current store. -/
def diagnosticAt (b : Nat) : StatePin := fun l ds x t =>
  ∃ ds0 H0 ph v k body, t = Llama2c.ReadCheckpoint.block b body v k [] ∧
    DiagnosticBlock l ds0 v x.machine.external b body ph ∧
    ReaderFrame l ds0 H0 ph ds x.machine ∧
    Agrees instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid

/-- The fatal edges are covered by the diagnostic exits (`checkpointExitB24`,
    `checkpointExitB25`, `checkpointExitB27`, `checkpointExitB29`). -/
theorem diagnosticContinues {l : Launch} {room : HeapRoom Concrete.accounts l}
    {words : ShutdownWords l} {device : PipeDevice l}
    (h : CheckpointReadHandoffs l room words device) (b : Nat) :
    Continues l (diagnosticAt b) h.diagOrdBudget := by
  rintro ds x t ⟨ds0, H0, ph, v, k, body, rfl, block, frame, agrees, running, only⟩
  obtain ⟨⟨indexed, framed⟩, cont⟩ :=
    h.diagnosticExit block frame frame.ex frame.at_ agrees running only frame.physical frame.kernel
  exact ⟨framed, indexed.game, cont⟩

/-- The entry state at a reached `.checkpoint` cut. -/
def cutAt (l : Launch) (ds : List Decision) (x : LinuxUserProofs.VM.State image) (t : Thread KernelData) : Prop :=
  x.machine = atPrefix l ds ∧ Agrees instrs.lifting x ∧ Running x l.tid t ∧ OnlyTask x.machine l.tid

/-- Assemble `FramedToCut` from the game and the site coverage at the cut. -/
theorem framedOfGame {l : Launch} {b : Nat} {ds : List Decision} {x : LinuxUserProofs.VM.State image}
    (game : ReaderGame l b x) (sites : SitesFrom l .weights ds) :
    FramedToCut l .weights (Here Concrete.carry l .weights) ds x (b + armedCount l.initial.external) :=
  ⟨⟨game.2.1, sites⟩, game.1⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointEntryStages
