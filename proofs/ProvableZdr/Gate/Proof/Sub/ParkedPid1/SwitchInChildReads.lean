import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExecRead
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The seven raw child handlers use isolation and prefix data at the actual source edge. -/
theorem switchIn_childReads {h s w answers a b} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (read : Control.gateByte s a = some b) :
    KernelFrame.HandlerReadOn [0,1,9,19,20,59,231] s answers a b := by
  intro tid r call child found member ran
  have mi := src.machine
  have pk := src.extra.prefixData mi
  have iso := src.extra.parentIsolation.readonly a
  have cases_ : ∀ n ∈ [0,1,9,19,20,59,231], n ∈ [0,1,19,20] ∨ n ∈ [9] ∨ n ∈ [59] ∨ n ∈ [231] := by decide
  rcases cases_ _ member with io | mmap | exec | exit
  · exact PhaseWindows.ChildReadsIO.io_readOn inv mi pk read iso call child found io ran
  · exact PhaseWindows.ChildMmapRead.mmap_readOn inv mi pk read call child found mmap ran
  · exact PhaseWindows.ChildExecRead.execve_readOn inv mi pk read iso call child found exec ran
  · exact PhaseWindows.ChildExitRead.exitGroup_readOn inv mi pk read iso call child found exit ran

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
