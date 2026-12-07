import ProvableZdr.Gate.Proof.Files.AttemptProcesses
import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.Proof.Files.MetadataOpen
import ProvableZdr.Gate.Proof.Files.OutsideTask

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

/-- The complete run decision, from the actual generated step through default
or ignored synchronous signals. A forced signal with SIG_IGN also takes its
default disposition. All namespace and signal-disposition premises are about
the source kernel. -/
theorem run_default_frame (platform : GeneratedPlatformFrame) {s u : KernelState} {i es}
    (process : Pid1ProcessFacts s.external)
    (actions : ∀ pid p, s.external.process? pid = some p → ∀ sig,
      (p.action sig).handler = Signal.SIG_DFL ∨ (p.action sig).handler = Signal.SIG_IGN)
    (step : Engine.step P s (.run i) = .next u es) : CopyFrame s.external u.external := by
  obtain kept | ⟨tid,task,after,trap,ref,_,_,ran,_,prior,done_⟩ :=
    run_frame_or_trapped (generatedStepFrame_of_platform platform) step
  · exact kept
  · obtain ⟨root,groups,threads⟩ := attempt_processes platform i task (.inr (.inr ⟨trap,ran⟩))
    apply prior.trans
    apply trapped_default_frame ref (root.trans process.rootNamespace) _ _ done_
    · obtain ⟨t,found,group,_,_⟩ := process.task
      apply Option.map_eq_some_iff.mp
      rw [threads,found,Option.map_some,group]
    · intro p present sig
      have before : s.external.process? ref.task.process = some p := by
        simpa only [KernelData.process?,groups] using present
      rcases actions _ _ before sig with default | ignored
      · simp [Engine.forcedHandler,default]
      · simp [Engine.forcedHandler,ignored]

end ProvableZdr.Gate.Proof.Files
