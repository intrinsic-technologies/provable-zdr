import ProvableZdr.Gate.Proof.Sub.KfChild.ReadPositiveNoWrite
import ProvableZdr.Gate.Proof.Machine.Extra.ReadWaitKind

/-! `ReadPositive`, unfolded and closed:
The `Extra.KernelStop.pid1_read_not_pipe_write` discharges the pipe-write exclusion of
`read_positive_of_noWrite`. -/

namespace ProvableZdr.Gate.Proof.Sub.KfChild
open Spec Spec.Gate LinuxUser

/-- **`ReadPositive`, unfolded.** A PID-1 marker read of positive count on a
nonempty pipe returns at least one byte, on reply and resume edges. -/
theorem read_positive {h : List Edge} {w : Cursor} (e : Edge) (id : PipeId) (bytes : ByteArray)
    (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (marker : Contracts.Attempt.MarkerRead e id bytes)
    (queued : Llama2c.pipeBytes e.before id ≠ []) : bytes.size ≠ 0 :=
  read_positive_of_noWrite e id bytes inv step marker queued
    (Extra.KernelStop.pid1_read_not_pipe_write inv.sourceFacts.extra.stop)

end ProvableZdr.Gate.Proof.Sub.KfChild
