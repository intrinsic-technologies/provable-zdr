import ProvableZdr.Gate.Proof.Machine.Quiet.SealedTail
import ProvableZdr.Gate.Proof.Machine.Quiet.SealedFinal
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealRows
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.CatalogFull

namespace ProvableZdr.Gate.Proof.Extra
open Spec Spec.Gate LinuxUser LinuxUserProofs

end ProvableZdr.Gate.Proof.Extra

namespace ProvableZdr.Gate.Proof.Fields.File7
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- On an accepted run, the inode frame preserves the byte of every listed page, even beyond
EOF. The single history induction provides the source facts needed for the file-page seal. -/
theorem run_tail_byte_of_source {h s w u es inputs size pages} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.run inputs) = .next u es)
    (found : s.external.fileSystem.contents.get? 7 = some (.known size pages))
    {q p} (row : pages[q / BackingStore.pageSize]? = some p) :
    u.external.backing.read p (q % BackingStore.pageSize) =
      s.external.backing.read p (q % BackingStore.pageSize) := by
  have sealed := Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames
    Quiet.Handlers.sealedFileRows inv src
  have frame := (Quiet.runFiles Quiet.Handlers.memoryInodes Quiet.cpuInodes step sealed src.machine.pid1.noKvm).1
  exact frame.bytes p (Quiet.file_page_mem found row) _ (Nat.mod_lt _ (by decide))

end ProvableZdr.Gate.Proof.Fields.File7
