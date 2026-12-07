import ProvableZdr.Gate.Proof.AttemptDrain
import ProvableZdr.Gate.Proof.FaithfulContracts

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser ProvableZdr.Spec.Gate ProvableZdr.Gate.Proof

theorem octets_cutQueue (run : ChildRun) : octets (cutQueue run) = jointOutput run := by
  cases h : run.jointStart <;> simp only [cutQueue, jointOutput, h] <;> rfl

theorem output_drain_of_attempt {tr : Trace} {q : Attempt} {run : ChildRun} {reader : OpenFileId}
    (attempt : AttemptDrain tr q run reader) (drained : q.drained = true) :
    q.output = jointOutput run := by
  obtain ⟨last, eof⟩ := attempt.eof drained
  rw [attempt.output, ← attempt.chain.complete eof, octets_cutQueue]

theorem output_drain_of_refinement {model : Model} {tr : Trace} {i : Nat} {q : Attempt}
    {f : Frame} {bytes : ByteArray} {run : ChildRun} {st : UInt32}
    (attempts : AttemptRefinement model tr) (emission : Emission model tr i q f bytes)
    (collected : Collected tr q run st) : q.output = jointOutput run := by
  obtain ⟨_, attempt⟩ := attempts.drain i q emission.index run collected.projection
  exact output_drain_of_attempt attempt collected.drained

end ProvableZdr.Gate.Contracts.Sink
