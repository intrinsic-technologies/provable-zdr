import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.Quiet.Footprint

/-! # The model-file half of `FileRowReplies` (definitions only)

`FileRowReplies` (`Sub/ChildAssembly/EffectFiles.lean`) is split on the spec's
`ModelWriter` (`Spec/Gate/Claim.lean`). The `Quiet.Handlers` modules prove the `¬ModelWriter`
half and the join; this file states PID 1's half, `ModelWriterReplies`, and the model-file shape
`ModelFileWhole` those modules take for the engine's private file mmaps of `/m`. The proofs
are in `ModelFile.lean`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Quiet

def ModelWriterReplies : Prop :=
  ∀ {h s w u es answers tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → MachineInv u → s.external.current = some tid →
    s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20] →
    Engine.step P s (.reply answers) = .next u es →
    (∀ c, (Edge.mk s (.reply answers) u es).call = some c →
      permittedCall installed ⟨s, .reply answers, u, es⟩ c) →
    FilePagesSealed s.external → ModelWriter ⟨s, .reply answers, u, es⟩ →
    OnlyModelFile ⟨s, .reply answers, u, es⟩
/-- No holes in the model file below its size (the indices `fillHoles` would fill). -/
def ModelFileWhole (k : KernelData) : Prop :=
  ∀ size pages, k.fileSystem.contents.get? 7 = some (.known size pages) →
    ∀ index < BackingStore.pageCount size, (pages.get? index).isSome

end ProvableZdr.Gate.Proof.Pid1Entries
