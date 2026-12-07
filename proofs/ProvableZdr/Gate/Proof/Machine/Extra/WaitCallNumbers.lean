import ProvableZdr.Gate.Contracts.Coverage.BlockedWait

/-! The call number behind a blocked pipe-write wait. Only `write` (1) and `writev` (20)
install these waits: `Pipe.write` blocks on `.pipeWrite`, and `Pipe.vector … true` blocks on
`.pipeWritev`, or on `.pipeWrite` for a one-buffer vector (`Pipe.writePass`). A resume re-block
keeps the saved entry. This file has the definitions only; `WaitCallNumbersInv` proves them at
every invariant state. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser

def WaitCallNumber : Wait → Nat → Prop
  | .pipeWrite .., nr => nr = 1 ∨ nr = 20
  | .pipeWritev .., nr => nr = 20
  | _, _ => True

def WaitCallNumbers (s : KernelState) : Prop :=
  ∀ tid task entry w, s.external.task? tid = some task → task.phase = .blocked entry w →
    WaitCallNumber w (Engine.syscallNumber entry.context).toNat

/-- A blocked pipe write of either kind was issued by `write` or `writev`. -/
theorem WaitCallNumbers.pipeWrite {s : KernelState} (calls : WaitCallNumbers s) {tid task entry f b n d}
    (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry (.pipeWrite f b n d)) :
    (Engine.syscallNumber entry.context).toNat = 1 ∨ (Engine.syscallNumber entry.context).toNat = 20 :=
  calls tid task entry _ found phase

/-- A blocked vector pipe write was issued by `writev`. -/
theorem WaitCallNumbers.pipeWritev {s : KernelState} (calls : WaitCallNumbers s) {tid task entry f bs n d}
    (found : s.external.task? tid = some task) (phase : task.phase = .blocked entry (.pipeWritev f bs n d)) :
    (Engine.syscallNumber entry.context).toNat = 20 :=
  calls tid task entry _ found phase

end ProvableZdr.Gate.Proof.Quiet.Handlers
