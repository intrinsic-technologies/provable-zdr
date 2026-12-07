import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ParentIsolationStep
import ProvableZdr.Gate.Proof.Pid1Prov.MmapArguments
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # PID 1's `mmap` arguments for `Pid1ReplyIsolation`

Truth-check result for `Pid1ReplyIsolation`: true on reached states, but its
hypotheses (`Invariant`, `MachineInv`, `PrefixData`, the source isolation) do not fix PID 1's
`mmap` arguments. A private file `mmap` gives each page within the file the file's page as its
backing (`Mmap.mapFilePages`, then `KernelData.syncFile`), which contradicts
`IsolatedPage`'s `pb ∉ k.fileSystem.pages`. `MachineInv`'s measured entry
(`Coverage.Pid1CallRegisters`) has no `mmap` clause; the arguments come from the archived issue
(`Pid1Prov.mmapArguments_at_reply`), whose history inputs are source facts. The premise is
`Sub.PhaseWindows.Pid1MmapArguments`; this file supplies it. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- The supplier inside the induction, from the source facts (no `Machine.Invariant`). -/
theorem pid1MmapArguments_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : Sub.PhaseWindows.Pid1MmapArguments s.external :=
  fun call _ nr => Pid1Prov.mmapArguments_at_reply inv src.machine src.extra.transfers
    src.prefixMachine call nr

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationProof
