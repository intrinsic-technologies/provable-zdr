import ProvableZdr.Gate.Proof.Machine.Extra.ForkSeed
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Extra.ChildTrack

/-- Physical open descriptions for the three IDs recorded by the monitor. -/
structure ForkEnds (s : KernelState) (input output status : PipeId) : Prop where
  stdin : descriptorFile? s pid1 2 = some (Llama2c.pipeFile input 0)
  outputReader : descriptorFile? s pid1 4 = some (Llama2c.pipeFile output 0)
  outputWriter : descriptorFile? s pid1 5 = some (Llama2c.pipeFile output 1)
  statusWriter : descriptorFile? s pid1 7 = some (Llama2c.pipeFile status 1)
  separate : status ≠ output

/-- At PID 1's pending fork the live descriptors contain the three pipe IDs of the
same monitor attempt. The output reader and writer name the same pipe, and the
status writer names a different one. -/
def ForkEndLookups (h : List Edge) (s : KernelState) : Prop :=
  ∀ {p}, MonitorAtFork h p → ForkEnds s p.input p.output p.status

/-- Source-local supplier used by the positive-fork arm of childTrack_step. -/
def ForkEndSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s →
    ∀ {call : KernelData.PendingSyscall s.external pid1},
      s.external.pendingSyscall? pid1 = some call → Engine.syscallNumber call.entry.context = 57 →
      ForkEndLookups h s

end ProvableZdr.Gate.Proof.Sub.ChildSetup
