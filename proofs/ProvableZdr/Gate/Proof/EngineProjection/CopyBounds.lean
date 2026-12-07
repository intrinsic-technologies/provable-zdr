import ProvableZdr.Gate.Proof.EngineProjection.VectorImport
import ProvableZdr.Gate.Proof.Machine.Extra.CopyGrowth
import ProvableZdr.Gate.Proof.EngineProjection.BackedMappings

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.EngineReplay Extra.KernelStop

theorem BackedFileMappings.of_pending {s tid} (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid)
    (actual : ∀ v m, (LinuxUserProofs.Memory.space s.external).mapping? v = some m → m.pastEnd = false) :
    BackedFileMappings s.external call.task.space := by
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  have sid : s.external.space? call.task.space = some (LinuxUserProofs.Memory.space s.external) := by
    simpa only [KernelData.currentSpace?,KernelData.currentTask?,cur,row,Option.bind_some] using pendingSpace image call
  intro addr m mapped
  apply actual (addr / BackingStore.pageSize) m
  simpa only [KernelData.mappingAt?,sid,Option.bind_some,AddressSpace.mappingAt?] using mapped

theorem BackedFileMappings.growth {k u sid} (before : BackedFileMappings k sid) (grown : KernelFrame.Grows k u) :
    BackedFileMappings u sid := by
  apply grown.induct_state before
  intro v id start n stack upper old addr m mapped
  cases missing : m.backing with
  | some page => simp [AddressSpace.Mapping.pastEnd,missing]
  | none => exact old _ _ (CopyGrowth.missing_backing_origin upper mapped missing)

theorem BackedFileMappings.arrayCopies {k u t} (backed : BackedFileMappings k t.space) (grown : KernelFrame.Grows k u)
    (addr : BitVec 64) (count : Nat) : VectorImport.ArrayCopies u t addr count :=
  fun _ _ => (backed.growth grown).copy _ _ _

end ProvableZdr.Gate.Proof.EngineProjectionCases
