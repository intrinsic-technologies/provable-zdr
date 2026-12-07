import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Contracts.Launch.ChildOutcome

/-! Premises of the attempt contracts (SPEC §5.2 steps 4–5).

(a) and (b) are about the LinuxUser model on boot prefixes of the shipped gate, and nothing about
the gate's monitor. They are proved in `Proof/ProcFrames.lean`. (c) is about the forked child of
one attempt, in the shape of `forked_attempt_outcomes` (`Contracts/Launch/ChildOutcome.lean`).
The attempt contracts take all three as hypotheses. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser

set_option quotPrecheck false
/-- The frozen projection's child-edge selector (`Spec.Gate.Projection`, private `childEdge`). -/
local notation "ChildEdge" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge

/-- The state after a prefix of edges taken from `start`. -/
def stateAfter (start : KernelState) (h : List Edge) : KernelState :=
  (h.getLast?.map Edge.after).getD start

/-- A prefix of an execution of the shipped gate from a permitted boot (the shape of
`Gate.Proof.Reached`, stated with the frozen `trace`). -/
def BootPrefix (m : Model) (h : List Edge) (s : KernelState) : Prop :=
  ∃ b s0 ds n, BootOk m gateElf b ∧ sBoot m gateElf b = some s0 ∧
    h = (trace s0 ds).edges.take n ∧ s = stateAfter s0 h

/-- Every call on the prefix is one the release permits (`Spec.Gate.permittedCall`, the edge-wise
policy in `OnlyVsock`). At assembly this comes from the proved gate cases, as in
`GateContract.monitor_valid`; it is not a further obligation. -/
def PermittedCalls (m : Model) (h : List Edge) : Prop :=
  ∀ e ∈ h, ∀ c, e.call = some c → permittedCall m e c

/-- The range of a published exit status: an 8-bit code, or a signal number below 128. -/
def StatusRange : ExitStatus → Prop
  | .exited code => code < 256
  | .killed sig _ => 0 < sig ∧ sig < 128

/-- (a) Exit-status provenance. On a reached prefix, a published status of the process led by
`tid` is in range, and, unless its parent notification is still pending (which happens only
with no task current, `KernelData.processesValid`), the same status was
emitted as `.exit` on an edge that the frozen projection selects for `tid`. The process stayed
in the table from that edge to the end of the prefix, so the event belongs to this incarnation. -/
def ExitProvenance (m : Model) : Prop :=
  ∀ {h : List Edge} {s : KernelState}, BootPrefix m h s → PermittedCalls m h →
    ∀ (tid : Tid) (p : Process) (st : ExitStatus),
      s.external.process? tid.toProcessId = some p → p.exitStatus = some st →
      StatusRange st ∧
      ((s.external.current = none ∧ s.external.notifyingChild = some tid.toProcessId) ∨
        ∃ (k : Nat) (e : Edge), h[k]? = some e ∧ Event.exit tid.toProcessId st ∈ e.events ∧
          ChildEdge tid e = true ∧
          ∀ (j : Nat) (x : Edge), k ≤ j → h[j]? = some x →
            (x.after.external.process? tid.toProcessId).isSome = true)

/-- (b) SIGKILL provenance. Take the PID-1 fork edge `h[i]` that created `tid`, and suppose the
process led by `tid` is in the table after every edge from the fork to the end of the prefix (so
the numeric `tid` names this incarnation throughout, and no earlier or later child with a reused
TID is meant). While it has a published status, that status is a SIGKILL exactly when PID 1's
first successful kill(tid, SIGKILL) after the fork found the child alive and its delivery is
observed (`deadlinePrefix` on the edges after the fork). -/
def SigkillProvenance (m : Model) : Prop :=
  ∀ {h : List Edge} {s : KernelState}, BootPrefix m h s → PermittedCalls m h →
    ∀ (i : Nat) (fork : Edge) (c : Call) (tid : Tid),
      h[i]? = some fork → fork.call = some c → c.tid = pid1 → c.nr = 57 →
      c.result = some (Int.ofNat tid.val) →
      (∀ (j : Nat) (x : Edge), i ≤ j → h[j]? = some x →
        (x.after.external.process? tid.toProcessId).isSome = true) →
      ∀ (p : Process) (st : ExitStatus),
        s.external.process? tid.toProcessId = some p → p.exitStatus = some st →
        ((∃ core, st = .killed Signal.SIGKILL core) ↔
          (deadlinePrefix tid (h.drop (i + 1))).isSome = true)

/-! ### (c) The forked child of an emitting attempt -/

export ProvableZdr.Gate.Proof (PreExecOutcome preExecObservation firstPreExecOutcome)

/-- PID 1's wait4 returns `tid` on `e`: the reap of the child (SPEC §5.2 step 5). -/
def Reaps (tid : Tid) (e : Edge) : Prop :=
  ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result = some (Int.ofNat tid.val)

/-- What the release's wait4 call site and PID 1's state give the reap on edge `e` with call `c`
(SPEC §5.2 step 5, `wait4(child, &status, 0, NULL)`): a status pointer and no rusage buffer; a
PID-1 task without seccomp filters and with no deliverable signal or rseq refresh, so that the
return to user mode leaves PID 1's memory alone; if PID 1 is blocked, its saved wait is this
call's child wait; and no KVM object, so the driver release at return changes nothing. -/
def WaitSite (e : Edge) (c : Call) : Prop :=
  c.args.arg2 ≠ 0 ∧ c.args.arg4 = 0 ∧
  (∃ task, e.before.external.task? pid1 = some task ∧ task.seccompFilters = [] ∧
    task.rseqNotify = false ∧ task.signalPending = false ∧
    ∀ entry w, task.phase = .blocked entry w →
      w = .child (.pid ⟨(c.args.arg1.setWidth 32).toNat⟩) c.args.arg2 c.args.arg4) ∧
  (∀ id file, e.before.external.openFiles.openFiles.get? id = some file → ∀ o, file.target ≠ .driver (.kvm o)) ∧
  e.before.external.drivers.kvm.vms.toList = []

/-- Every exit of the child on `es` is the gate's SIGKILL, or the loader death that the frozen
statement names (`LoaderDeathFor`). -/
def KilledOrLoader (tr : Trace) (q : Attempt) (tid : Tid) (es : List Edge) : Prop :=
  ∀ e ∈ es, ∀ st, Event.exit tid.toProcessId st ∈ e.events →
    (∃ core, st = .killed Signal.SIGKILL core) ∨ LoaderDeathFor tr q

/-- (c) The forked child of an emitting attempt. The attempt splits at PID 1's fork of `tid`
(`forked_attempt_suffix`). PID 1 makes no wait4 or kill call before the fork and
completes at most one kill after it (SPEC §5.2 step 5). The child is new at the fork and stays in the table after
each edge from the fork until PID 1's wait4 reaps it, and not after it within the attempt. PID 1's
wait4 calls are at the release's call site. The first pre-exec outcome after the fork (none |
exec | marker | reporter blocked, immutable once set, `forked_attempt_outcomes`)
fixes what the child can do:
* pending, it dies only of the gate's SIGKILL (or in the kernel loader, which the statement names);
* until and at its first outcome, likewise;
* after a written marker, PID 1's first read of the status pipe returns that byte, not EOF;
* after a failed marker write it calls `pause()`, so again only the SIGKILL ends it. -/
def ChildOutcome (m : Model) : Prop :=
  ∀ {h : List Edge} {s : KernelState}, BootPrefix m h s → PermittedCalls m h →
    ∀ (idx : Nat) (q : Attempt) (tid : Tid) (status : PipeId),
      (monitor m ⟨h, none⟩).attempts[idx]? = some q → q.emittedReply.isSome = true →
      q.child = some tid → q.pipes[2]? = some status →
      ∃ prior fork suffix c, attemptEdges ⟨h, none⟩ q = prior ++ fork :: suffix ∧
        fork.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧ c.result = some (Int.ofNat tid.val) ∧
        1 < tid.val ∧ tid.val < pidMaxLimit ∧ fork.before.external.process? tid.toProcessId = none ∧
        (∀ e ∈ prior, ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 61 ∧ c.nr ≠ 62) ∧
        (∀ (j j' : Nat) (x x' : Edge) (c c' : Call) (r r' : Int), suffix[j]? = some x → suffix[j']? = some x' →
          x.call = some c → x'.call = some c' → c.tid = pid1 → c'.tid = pid1 → c.nr = 62 → c'.nr = 62 →
          c.result = some r → c'.result = some r' → j = j') ∧
        (∀ (j : Nat) (x : Edge), (fork :: suffix)[j]? = some x →
          ((x.after.external.process? tid.toProcessId).isSome = true ↔
            ∀ (i : Nat) (y : Edge), i ≤ j → (fork :: suffix)[i]? = some y → ¬Reaps tid y)) ∧
        (∀ e ∈ suffix, ∀ c, e.call = some c → c.tid = pid1 → c.nr = 61 → WaitSite e c) ∧
        match firstPreExecOutcome tid status suffix with
        | none => KilledOrLoader ⟨h, none⟩ q tid suffix
        | some o => ∃ earlier edge later, suffix = earlier ++ edge :: later ∧
            preExecObservation tid status edge = some o ∧
            (∀ e ∈ earlier, preExecObservation tid status e = none) ∧
            KilledOrLoader ⟨h, none⟩ q tid (earlier ++ [edge]) ∧
            match o with
            | .execCommitted => True
            | .markerWritten => q.marker ≠ some .empty
            | .reporterBlocked => KilledOrLoader ⟨h, none⟩ q tid later

end ProvableZdr.Gate.Contracts.Attempt
