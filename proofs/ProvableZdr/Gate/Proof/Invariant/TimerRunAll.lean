import ProvableZdr.Gate.Proof.Invariant.TimerSignalDelivery
import ProvableZdr.Gate.Proof.Invariant.TimerRun

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- An accepted instruction, with any signal dispositions, preserves all
open descriptions. The trap path allows handler entry, partial frame writes,
forced SIGSEGV, subsequent delivery and the user-return rseq update. -/
theorem run_files (platform : Files.GeneratedPlatformFrame) (fp : SavedFpView P)
    {s u i es} (process : Pid1ProcessFacts s.external)
    (step : Engine.step P s (.run i) = .next u es) : u.external.openFiles = s.external.openFiles := by
  obtain ordinary | ⟨tid,task,after,trap,ref,_,_,ran,_,old,delivery⟩ := Files.run_relation_or_trapped
    (fun k v => v.openFiles = k.openFiles) (fun i t => attempt_files platform i t)
    (fun _ _ prior => prior) step
  · exact ordinary
  · obtain ⟨root,_,threads⟩ := Files.attempt_processes platform i task (.inr (.inr ⟨trap,ran⟩))
    have safe : SignalViewAt s.external after.external :=
      Prod.ext old (Prod.ext root (threads _))
    have post := trapped_view safe fp (fatal_view_of_init process) ref trap i.failingFrameGrowths
    rw [delivery] at post
    exact congrArg Prod.fst post

end ProvableZdr.Gate.Proof.Timerfd
