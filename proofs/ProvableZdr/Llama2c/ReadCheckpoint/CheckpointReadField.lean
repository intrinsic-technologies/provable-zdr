import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadRow

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86 X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs FileReader Img Musl.Stdio Musl.Stdio.ReadFileVector Llama2c.Calls Mallocng.ScratchDepth.Interior

structure CheckpointReadInputs (l : Launch)
    (room : HeapRoom Concrete.accounts l) (words : ShutdownWords l)
    (device : PipeDevice l) where
  limit : Nat
  suffix : Nat
  entry : ∀ s, Here Concrete.carry l .checkpoint s →
    ∃ (p : FileReader.FileMalloc l), B16CloseSite l p ∧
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

def CheckpointReadInputs.evidence {l : Launch}
    {room : HeapRoom Concrete.accounts l} {words : ShutdownWords l}
    {device : PipeDevice l} (inputs : CheckpointReadInputs l room words device) :
    ∃ limit suffix, CheckpointReadEvidence l room words device limit suffix :=
  ⟨inputs.limit, inputs.suffix, CheckpointReadEvidence.mk (l:=l) (room:=room) (words:=words) (device:=device) inputs.entry inputs.sites⟩

/-- Construct row inputs from the owner-facing entry and site packages. -/
def checkpointReadInputsOf {l : Launch}
    {room : HeapRoom Concrete.accounts l} {words : ShutdownWords l}
    {device : PipeDevice l} (limit suffix : Nat)
    (entry : ∀ s, Here Concrete.carry l .checkpoint s →
      ∃ (p : FileReader.FileMalloc l), B16CloseSite l p ∧
      ∃ (F : CallerFrame l instrs (Here Concrete.carry l .weights))
        (x : LinuxUserProofs.VM.State image) (t : Thread KernelData) (n : Nat)
        (Q : List (KernelState × Decision) → Thread KernelData → Prop),
        x.machine = s ∧ F.holds x ∧ Agrees instrs.lifting x ∧
        Running x l.tid t ∧ OnlyTask x.machine l.tid ∧ n ≤ limit ∧
        F.expiryBudget ≤ suffix ∧
        CallSteps instrs.lifting l.tid recordReply ExpiryKeeps Q n [] t ∧
        (∀ y acc u, F.holds y → Agrees instrs.lifting y →
          Running y l.tid u → OnlyTask y.machine l.tid → Q acc u →
          ToCut l (Here Concrete.carry l .weights) y.machine suffix))
    (sites : ∀ ds, SiteBoundary l .checkpoint ds →
      (Ladder.trace P l.initial ds).ending = .exhausted → SitesFrom l .weights ds) :
    CheckpointReadInputs l room words device :=
  ⟨limit, suffix, entry, sites⟩


theorem checkpointReadField
    (inputs : ∀ l, ∀ room : HeapRoom Concrete.accounts l,
      ∀ words : ShutdownWords l, ∀ device : PipeDevice l,
      CheckpointReadInputs l room words device) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      Leg Concrete.carry l .checkpoint .weights := by
  intro l room words device
  have evidence : ∀ l', ∀ room' : HeapRoom Concrete.accounts l',
      ∀ words' : ShutdownWords l', ∀ device' : PipeDevice l',
      ∃ limit suffix, CheckpointReadEvidence l' room' words' device' limit suffix := by
    intro l' room' words' device'
    obtain ⟨limit, suffix, entry, sites⟩ := inputs l' room' words' device'
    exact ⟨limit, suffix, CheckpointReadEvidence.mk entry sites⟩
  exact checkpointRead evidence l room words device

theorem checkpointReadFieldSites
    (inputs : ∀ l, ∀ room : HeapRoom Concrete.accounts l,
      ∀ words : ShutdownWords l, ∀ device : PipeDevice l,
      CheckpointReadInputs l room words device) :
    ∀ l, HeapRoom Concrete.accounts l → ShutdownWords l → PipeDevice l →
      SiteInterval l .checkpoint (some .weights) := by
  intro l room words device
  have evidence : ∀ l', ∀ room' : HeapRoom Concrete.accounts l',
      ∀ words' : ShutdownWords l', ∀ device' : PipeDevice l',
      ∃ limit suffix, CheckpointReadEvidence l' room' words' device' limit suffix := by
    intro l' room' words' device'
    obtain ⟨limit, suffix, entry, sites⟩ := inputs l' room' words' device'
    exact ⟨limit, suffix, CheckpointReadEvidence.mk entry sites⟩
  exact checkpointReadSites evidence l room words device

end ProvableZdr.Llama2c.ReadCheckpoint
