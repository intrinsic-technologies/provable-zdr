import ProvableZdr.Gate.TraceProofs.ChildSink

/-! Consequences of the frozen gate's ordered step matching. The gate's frame supplies
the sink continuity between selected child edges, even when PID 1 takes intervening turns. -/

namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser
open ProvableZdr.Gate.Proof

def sinkAtEnd (sink : PipeId) (initial : List UInt8) (edges : List Edge) : List UInt8 :=
  ((edges.getLast?.map fun e => Llama2c.pipeBytes e.after sink).getD initial)

theorem sinkAtEnd_cons (sink : PipeId) (initial : List UInt8) (e : Edge) (tail : List Edge) :
    sinkAtEnd sink initial (e :: tail) = sinkAtEnd sink (Llama2c.pipeBytes e.after sink) tail := by
  cases tail <;> rfl

/-- Later administrative decisions can be present if they emit nothing after exit. -/
def NoEventsAfterExit : List Edge → Prop
  | [] => True
  | e :: es => ((Ladder.exitStatus? e.events).isSome = true → es.flatMap Edge.events = []) ∧
    NoEventsAfterExit es

theorem admitted_ladder_events {s final : KernelState} {es : List Edge} (run : AdmittedEdges s es final)
    (ends : NoEventsAfterExit es) :
    (Ladder.trace P s (es.map Edge.decision)).events = es.flatMap Edge.events := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨rfl, step, later⟩ := run
    simp only [List.map_cons, List.flatMap_cons, Ladder.trace, step]
    cases stop : (Ladder.exitStatus? e.events).isSome with
    | true => simp [ends.1 stop]
    | false => simp [ih later ends.2]

/-- The standalone decision witness required by a completed faithful reply. -/
theorem completed_events {tid loaded joint solo final}
    (admitted : AdmittedEdges loaded solo final) (ends : NoEventsAfterExit solo)
    (agreed : replayEvents tid false joint solo = true) :
    ∃ ds, (Ladder.trace P loaded ds).events = joint.flatMap Edge.events := by
  refine ⟨solo.map Edge.decision, (admitted_ladder_events admitted ends).trans ?_⟩
  by_cases ne : solo.flatMap Edge.events = joint.flatMap Edge.events
  · exact ne
  exfalso
  have diff : (joint.flatMap Edge.events == solo.flatMap Edge.events) = false :=
    beq_eq_false_iff_ne.mpr (Ne.symm ne)
  simp [replayEvents, diff] at agreed
  split at agreed <;> simp_all
  split at agreed <;> simp_all

end ProvableZdr.Gate.FrameProofs
