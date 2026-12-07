import ProvableZdr.Llama2c.Pipe.Site

namespace ProvableZdr.Llama2c.Composition

open LinuxUser Spec Spec.Llama2c

/-- Neither output FILE has buffered bytes and the shared sink is empty. -/
structure NoOutputYet (l : Launch) (s : KernelState) : Prop where
  sink : pipeBytes s l.ports.sink = []
  stdout : stdoutPending s = 0
  stderr : stderrPending s = 0

/-- A fresh diagnostic fits at its first write, including both checkpoint
    failure messages (22 and 13 bytes). -/
def NoOutputYet.diagnosticCharge {l s} (h : NoOutputYet l s) (e : SyscallEntry)
    (n : Nat) (short : n ≤ 22) : WriteCharge l s e n := by
  refine ⟨0, n, Nat.zero_add _, ?_⟩
  have fits : 22 ≤ Llama2c.outMax := by decide
  simpa [h.sink, h.stdout, h.stderr] using Nat.le_trans short fits

end ProvableZdr.Llama2c.Composition
