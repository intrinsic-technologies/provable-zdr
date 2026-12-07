import ProvableZdr.Llama2c.ChatLoop.OutputCharge
import ProvableZdr.Llama2c.Pipe.Capacity
import ProvableZdr.Llama2c.Pipe.Launch

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser Spec Spec.Llama2c Spec.Llama2c Composition Llama2c.ChatLoop

theorem queued_eq {s : KernelState} {id : PipeId} {q : Pipe}
    (found : s.external.pipe? id = some q) : queued q = (pipeBytes s id).length := by
  simp [pipeBytes, found, queued]

theorem launch_sink (l : Launch) :
    ∃ q, l.initial.external.pipe? l.ports.sink = some q ∧ Packed q ∧ queued q = 0 := by
  obtain ⟨_, q, _, _, _, _, hq, empty, _, _⟩ := l.ok.queues
  exact ⟨q, hq, packed_empty empty, by simp [queued, empty]⟩

/-- A write may combine pending output with fresh bytes. Both streams share the sink.
The caller charges even a final newline that has only reached a libc buffer. -/
theorem charged_write {s : KernelState} {sink : PipeId} {pos spent trailing stdout stderr n : Nat}
    (steps : pos ≤ nSteps) (before : spent ≤ prefixLimit pos) (last : trailing ≤ 1)
    (charged : (pipeBytes s sink).length + stdout + stderr ≤ spent + trailing)
    (request : n ≤ stdout + stderr) :
    (pipeBytes s sink).length + n ≤ outMax := by
  have limit := total steps before last
  omega

/-- A partial flush preserves the joint account, including unsent stderr. -/
theorem flush_bound {s t : KernelState} {sink : PipeId} {pending sent : Nat}
    (before : (pipeBytes s sink).length + pending ≤ outMax) (part : sent ≤ pending)
    (effect : (pipeBytes t sink).length = (pipeBytes s sink).length + sent) :
    (pipeBytes t sink).length + (pending-sent) ≤ outMax ∧
    (pipeBytes t sink).length ≤ outMax := by
  obtain ⟨account, delivered⟩ := flush before part
  rw [effect]
  exact ⟨account ▸ before, delivered⟩

end ProvableZdr.Llama2c.Pipe
