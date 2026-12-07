import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointAfterMalloc
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointWeightsReceipt
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs FileReader Img Musl.Stdio Musl.Stdio.ReadFileVector Llama2c.Calls Mallocng.ScratchDepth.Interior

/-- The single b16 obligation consumed by the reader's fclose/reopen splice.
    T's `FileOrigin.atFclose` supplies this function for every reached
    `ToldAt` prefix. -/
abbrev B16CloseSite (l : Launch) (p : FileMalloc l) : Prop :=
  ∀ {pages : ReadFileVector.Pages} {α : Type}
    {obs : KernelState → Decision → List α} {base prior : List α}
    {out : Fdopen.Out},
    ToldAt p pages 488 obs base prior out → CloseSite l out

/-- Evidence at the row entry. The `entry` field is the only place where the
    concrete reader call chain and its b16 close site enter the generic row
    adapter. -/
structure CheckpointReadEvidence (l : Launch)
    (room : HeapRoom Concrete.accounts l) (words : ShutdownWords l)
    (device : PipeDevice l) (limit suffix : Nat) : Prop where
  entry : ∀ s, Here Concrete.carry l .checkpoint s →
    ∃ (p : FileMalloc l), B16CloseSite l p ∧
    ∃ (F : CallerFrame l instrs (Here Concrete.carry l .weights))
      (x : LinuxUserProofs.VM.State image) (t : Thread KernelData) (n : Nat)
      (Q : List (KernelState × Decision) → Thread KernelData → Prop),
      x.machine = s ∧ F.holds x ∧ Agrees instrs.lifting x ∧
      Running x l.tid t ∧ OnlyTask x.machine l.tid ∧ n ≤ limit ∧
      F.expiryBudget ≤ suffix ∧
      CallSteps instrs.lifting l.tid recordReply ExpiryKeeps Q n [] t ∧
      (∀ y acc u, F.holds y → Agrees instrs.lifting y →
        Running y l.tid u → OnlyTask y.machine l.tid → Q acc u →
        ToCut l (Here Concrete.carry l .weights) y.machine suffix)
  sites : ∀ ds, SiteBoundary l .checkpoint ds →
    (Ladder.trace P l.initial ds).ending = .exhausted →
      SitesFrom l .weights ds

/-- The generic composition of the reader's lifted call chain. Its proof uses
    the shared expiry-aware call-step adapter and the site interval adapter. -/
theorem checkpointReadAndSites {l : Launch}
    {room : HeapRoom Concrete.accounts l} {words : ShutdownWords l}
    {device : PipeDevice l} {limit suffix : Nat}
    (h : CheckpointReadEvidence l room words device limit suffix) :
    Leg Concrete.carry l .checkpoint .weights ∧
      SiteInterval l .checkpoint (some .weights) := by
  constructor
  · apply CallLegs.legOfCallSteps instrs recordReply limit suffix
    intro s hs
    obtain ⟨p, closeSite, F,x,t,n,Q,eq,held,agree,run,only,bound,expiry,walk,endpoint⟩ :=
      h.entry s hs
    exact ⟨F,x,t,n,Q,eq,held,agree,run,only,bound,expiry,walk,endpoint⟩
  · exact CallLegs.SitesFrom.interval h.sites

/-- Part-shaped row theorem. -/
theorem checkpointRead
    (h : ∀ l, ∀ room : HeapRoom Concrete.accounts l,
      ∀ words : ShutdownWords l, ∀ device : PipeDevice l,
      ∃ limit suffix, CheckpointReadEvidence l room words device limit suffix) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      Leg Concrete.carry l .checkpoint .weights := by
  intro l room words device
  obtain ⟨limit,suffix,evidence⟩ := h l room words device
  exact (checkpointReadAndSites evidence).1

/-- Part-shaped site companion. -/
theorem checkpointReadSites
    (h : ∀ l, ∀ room : HeapRoom Concrete.accounts l,
      ∀ words : ShutdownWords l, ∀ device : PipeDevice l,
      ∃ limit suffix, CheckpointReadEvidence l room words device limit suffix) :
    ∀ l, ∀ room : HeapRoom Concrete.accounts l,
      ∀ words : ShutdownWords l, ∀ device : PipeDevice l,
      SiteInterval l .checkpoint (some .weights) := by
  intro l room words device
  obtain ⟨limit,suffix,evidence⟩ := h l room words device
  exact (checkpointReadAndSites evidence).2

end ProvableZdr.Llama2c.ReadCheckpoint
