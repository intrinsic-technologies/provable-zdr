import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Spec.Llama2c.Statements

/-! # The status pipe before the fork (`marker_excludes_exec.fresh`)

`StatusEmpty h s`: while the session starts an attempt, the attempt's third pipe (the status pipe,
`pipes[2]`) holds no bytes in `s`.

`StatusEmptyAtClose`: this holds at the pending input close of the request preparation (the close
call whose wrapper frame returns to `0x40340e`). Between the third `pipe2` and that close, PID 1
runs alone, the third `pipe2` creates `pipes[2]` empty, and the only call completed in between is
the input `write` (on `fd0`, a description of `pipes[0]`, which is not `pipes[2]`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
open Spec Spec.Gate LinuxUser CallSetup

/-- The status pipe of the attempt the session is starting is empty. -/
def StatusEmpty (h : List Edge) (s : KernelState) : Prop :=
  ∀ keys i q id2, (monAt installed h).session.phase = .starting keys i →
    (monAt installed h).attempts[i]? = some q → q.pipes[2]? = some id2 →
    Llama2c.pipeBytes s id2 = []

/-- At the pending input close of the request preparation, the status pipe is empty. -/
def StatusEmptyAtClose : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {f : CallFrame} {id0 : PipeId} {fd0 : Nat},
    Invariant installed h s w → (callStack h).head? = some f → f.continuation = 0x40340e →
    ProvableZdr.Gate.Proof.Launch.PendingPipeClose id0 fd0 s → StatusEmpty h s

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Marker
