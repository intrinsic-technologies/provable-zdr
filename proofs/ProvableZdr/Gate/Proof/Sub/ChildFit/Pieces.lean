import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ChildCallTypes
import ProvableZdr.Gate.Proof.Sub.ChildFit.Calm

/-!
# Fixed targets for the pieces of `gate_child_handlers` and `gate_child_resume`

`gate_child_handlers (held : Pid1HoldsSockets) : GateChildHandlers` and
`gate_child_resume (held : Pid1HoldsSockets) : GateChildResume` are assembled in this directory
from the statements below. Each is a `Prop`; the assembly takes them as hypotheses.

Consumed by the assembly (proved elsewhere):

* `WritePiece` (D): `write` 1 of a child, to a pipe (`ChildWritesPipe`), with its `SIGPIPE`.
* `Dup2Piece` (E): `dup2` 33 of a child.
* `ExecvePiece` (F): `execve` 59 of a child. Its conclusion has the shape of
  `Extra.EngineReplay.ExecHandlerQuiet`, so `ExecvePiece held` supplies it.
* `ResumePiece` (H): the accepted retry of a child's blocked call (`GateChildResume`).

Provided in this directory for the pieces above (stated here, proved with the exit stages):

* `FatalCalm`: `Syscalls.Exit.fatal` of a thread group without PID 1's task is `Calm`
  (`Calm.lean`). A pipe write without a reader reaches it through `SendSignal.killCaller`.
* `DispatchCalm`: the catalog's return wrapper (`withDriverReleaseOnReturn`) keeps `Calm`.
* `FitAt`: at a child's call, `Fit` holds for PID 1's descriptor table.

With these, a handler body `b` shown `Calm T b` gives `QuietResult` by `Calm.result`.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof.Extra.EngineReplay (QuietResult)
open ProvableZdr.Gate.Proof.Sub.ExecIsolation (ChildWritesPipe GateChildResume)

/-- Every socket description is named by a descriptor of PID 1. -/
def SocketsInPid1Table (s : KernelState) : Prop := ∀ id file sock, s.external.openFiles.openFiles.get? id = some file → file.target = .socket sock → ∃ fd, descriptorId s pid1 fd = some id

/-- Premise (`Pid1HoldsSockets`): at every reached state each socket description is
named by a descriptor of PID 1, so a child's release of its copy (at `close`, `dup2`, `execve`
or exit) is never the final one and emits nothing. -/
def Pid1HoldsSockets : Prop := ∀ {h s w}, Invariant installed h s w → SocketsInPid1Table s

/-- The syscall conjunct of `GateChildHandlers` at one call number, without the edge premises
(`Engine.step` and `ChildWritesPipe`). For `n = 59` it is `Extra.EngineReplay.ExecHandlerQuiet`. -/
def ChildCallQuiet (n : BitVec 64) : Prop :=
  ∀ {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    s.external.current = some tid → s.external.pendingSyscall? tid = some call →
    Engine.syscallNumber call.entry.context = n →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    QuietResult s r

/-- The syscall conjunct of `GateChildHandlers` at `write` 1, with the edge premises: the accepted
step and `ChildWritesPipe` (the written file is a pipe end). -/
def ChildWriteQuiet : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {tid : Tid} {answers : List Syscalls.Answer}
    {es : List Event} {r : Syscalls.Result} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    s.external.current = some tid → s.external.pendingSyscall? tid = some call →
    Engine.syscallNumber call.entry.context = 1 →
    Engine.step P s (.reply answers) = .next u es → ChildWritesPipe ⟨s, .reply answers, u, es⟩ →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    QuietResult s r

/-- Piece D: `write` 1 of a child to a pipe, including `SIGPIPE` without a reader. -/
def WritePiece : Prop := Pid1HoldsSockets → ChildWriteQuiet

/-- Piece E: `dup2` 33 of a child. -/
def Dup2Piece : Prop := Pid1HoldsSockets → ChildCallQuiet 33

/-- Piece F: `execve` 59 of a child (`Extra.EngineReplay.ExecHandlerQuiet` given `held`). -/
def ExecvePiece : Prop := Pid1HoldsSockets → ChildCallQuiet 59

/-- Piece H: the accepted retry of a child's blocked call. -/
def ResumePiece : Prop := Pid1HoldsSockets → GateChildResume

/-- Provided here (exit stages): a fatal group exit of a thread group other than PID 1's keeps
`Fit`, `Keeps` and appends only silent events. -/
def FatalCalm : Prop :=
  ∀ (T : FileTableId) (pid : ProcessId) (status : ExitStatus) {ctx : Context} {v : Outcome}
    {last : Context}, Fit T ctx.kernel → (∀ t, ctx.kernel.task? pid1 = some t → t.process ≠ pid) →
    (Exit.fatal pid status).run ctx = .ok (v, last) →
    Fit T last.kernel ∧ Keeps T ctx.kernel last.kernel ∧ Emits ctx last

/-- Provided here (dispatch): the catalog's return wrapper keeps `Calm`. -/
def DispatchCalm : Prop :=
  ∀ (T : FileTableId) (body : SysM Outcome), Calm T body → Calm T (withDriverReleaseOnReturn body)

/-- Provided here: at a child's call `Fit` holds for PID 1's descriptor table. -/
def FitAt : Prop :=
  Pid1HoldsSockets → ∀ {h s w tid}, Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    s.external.current = some tid →
    ∃ init, s.external.task? pid1 = some init ∧ Fit init.fileTable s.external

end ProvableZdr.Gate.Proof.Sub.ChildFit
