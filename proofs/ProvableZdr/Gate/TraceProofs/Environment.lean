import ProvableZdr.Gate.TraceProofs.ChildSink
import LinuxUserProofs.Process.EnvironmentPipes
import LinuxUserProofs.VM.ExternalPipe

/-! Discharge the non-task decisions in an admitted gate interval. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser ProvableZdr.Gate.Proof LinuxUserProofs.TwoProcessFrame

private theorem bytes_of_pipes {s u : KernelState} (preserved : u.external.pipes = s.external.pipes)
    (id : PipeId) : Llama2c.pipeBytes u id = Llama2c.pipeBytes s id := by
  simp only [Llama2c.pipeBytes, KernelData.pipe?, preserved]

/-- With no acting task, the only possible reply publishes a pending exit. All other
accepted actorless decisions are a timer, an external reap, or a network event. -/
theorem actorless_sink (e : Edge) (id : PipeId) (actor : e.actor = none)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    Llama2c.pipeBytes e.after id = Llama2c.pipeBytes e.before id := by
  apply bytes_of_pipes
  cases dec : e.decision <;> rw [dec] at step <;> simp only [Edge.actor, dec] at actor
  case network => exact network_pipes step
  case trigger => exact trigger_pipes step
  case reapExternal => exact reapExternal_pipes step
  case externalPipeEnd => exact (LinuxUserProofs.engine_externalPipeEnd_ne_next step).elim
  case schedule => contradiction
  case resume => contradiction
  case run =>
    simp only [Engine.step, actor, Option.isNone_none, Bool.true_and] at step
    split at step <;> contradiction
  case reply ans =>
    simp only [Engine.step, actor, Option.isNone_none, Bool.true_and] at step
    split at step
    · split at step
      · rename_i next es received
        have eq := (Step.Result.next.inj step).1
        exact (congrArg (fun s : KernelState => s.external.pipes) eq.symm).trans (notify_pipes (next := next) received)
      · contradiction
    · contradiction

/-- Each real child turn has been selected even if it is a resume on an idle CPU. -/
theorem own_actor_selected (e : Edge) (tid : Tid) (actor : e.actor = some tid) :
    ChildSink.selected tid e = true := by
  cases e with
  | mk before d after es =>
    cases d <;> simp_all [Edge.actor, ChildSink.selected]

end ProvableZdr.Gate.FrameProofs
