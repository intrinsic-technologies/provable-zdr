import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.IO

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open Spec Spec.Gate LinuxUser
open Extra.EngineReplay (QuietResult)

/-- A `write` that the edge completes or retries goes to a pipe: the file of its descriptor (or,
on a retry, of its held wait) is a pipe end. `GateChildMarker` gives it for the child of the
active attempt. Without it a child's `write` to descriptor 1 while descriptor 1 is still its copy of
the session socket would send a stream packet. -/
def ChildWritesPipe (e : Edge) : Prop :=
  ∀ c, e.call = some c → c.nr = 1 → ∃ f p, e.callFile c = some f ∧ f.target = .pipe p

/-- NEEDS (kernel handlers): the handler of a pending call of a task other than PID 1 outside
`/engine`, and a stage of its exit, produce no socket output and keep the NSM log, when a `write`
of the edge goes to a pipe (`ChildWritesPipe`) and the task is the selected one (an exit stage runs
on the selected task, `Syscalls.Exit.advance`). The calls are `write` 1, `dup2` 33, `pause` 34,
`execve` 59, `setresuid` 117, `setresgid` 119, `exit_group` 231 and `prlimit64` 302
(`ChildGateCalls`). The hypotheses of `Extra.EngineReplay.acceptedChild` are the same statements
for a task in `/engine`. -/
def GateChildHandlers : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {answers : List Syscalls.Answer}
    {es : List Event} {tid : Tid},
    Invariant installed h s w → MachineInv s → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    s.external.current = some tid →
    Engine.step P s (.reply answers) = .next u es → ChildWritesPipe ⟨s, .reply answers, u, es⟩ →
    (∀ (call : KernelData.PendingSyscall s.external tid) r,
      s.external.pendingSyscall? tid = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      QuietResult s r) ∧
    (∀ task work r, s.external.task? tid = some task → task.phase = .exiting work →
      Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) =
        .ok r → QuietResult s r)

/-- NEEDS (kernel retry): the accepted retry of the blocked call of a task other than PID 1
outside `/engine` (`pause`, or the one-byte status write to a pipe, `ChildWritesPipe`) has no
socket output and keeps the NSM log. -/
def GateChildResume : Prop :=
  ∀ {h : List Edge} {s u : KernelState} {w : Cursor} {answers : List Syscalls.Answer}
    {es : List Event} {tid : Tid},
    Invariant installed h s w → MachineInv s → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    Engine.step P s (.resume tid answers) = .next u es →
    ChildWritesPipe ⟨s, .resume tid answers, u, es⟩ →
    es.filterMap installed.vsock.output = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
