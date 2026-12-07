import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Source
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkSpill
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildForkEngine
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildOutside
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecFrame

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate

/-- Source-local form of the stable pathname at a pending child execve. -/
private def ExecPathSrc : Prop :=
  ∀ {h s w} {tid : Tid} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → MachineInv s → tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call → Engine.syscallNumber call.entry.context = 59 →
    ∃ S, Sub.ExecIsolation.ExecPathStable s call S

theorem execPathSrc : ExecPathSrc := by
  intro h s w tid call inv src mi other _ nr
  obtain ⟨pre, f, tail, p, cut, birth, live, walk⟩ :=
    pending_walk inv mi src.extra.childTrack other call nr
  have frame := SetupFrame.along_of_exec inv src other forkSpill forkEngine
    CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk
  have path := (frame.resolve_left (OutsideFrame.pending_inside mi other call nr)).path
  have saved := path.saved mi other call nr
  obtain ⟨S, start, grow, literal⟩ :=
    Sub.ChildExecPath.stable_of_pending mi other call (saved.address call) saved.1
  refine ⟨S, start, grow, ?_⟩
  intro k hk space allocation path found copied
  exact (literal k hk space allocation path found copied).trans (by decide)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
