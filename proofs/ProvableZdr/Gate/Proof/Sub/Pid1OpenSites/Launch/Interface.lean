import ProvableZdr.Gate.Proof.GateCase
import ProvableZdr.Gate.Proof.Machine.Defs

/-! # LaunchParentCalls: the statements shared by its slices

`LaunchParentCalls` (`Sub/ExecIsolation/LaunchOther.lean`, restated here as `ParentCalls`) is every
reply to PID 1 and every resume of PID 1 at the launch site. This file holds definitions only:
the statements each slice proves and the others assume.

* **A/D** `LaunchCall h e` is what one call edge must supply for the generic effect.
  `PreClockCalls` (slice A) and `PostForkCalls` (slice D) supply it; slice A turns it into
  `ParentCalls`.
* **B** `ForkAttempts`, `KillAttempts`, `WaitAttempts`, `SinkReadAttempts`: the attempt history and
  the child's lifetime across the four calls that `Successor.attempts_quiet_syscall` excludes.
  Each takes the monitor's update of the active attempt as a row (`ForkRow` and its siblings).
* **C** `ForkSite`, `ParentCloseSite`, `SleepSite`, `KillSite`, `WaitSite`, `MarkerReadSite`,
  `OutputReadSite`, with `LaunchActive`, `PostForkNumbers` and `PostForkSampled`: the monitor's
  stage and the arguments at PID 1's saved call. They are stated per syscall number, so the calls
  of `Request::cleanup` (0x400400) fall under `KillSite`, `WaitSite` and `ParentCloseSite`.
  The statements that speak of the fork call on carry `¬ Prepare h s`; `PrepareSite` (slice A)
  covers the saved calls of the prepare code.

The split between A and D is the header PID 1 last stood on (`headerAt`): the launch entry
0x400eb5 up to the clock sample (`Prepare`), the fork call 0x4037a5 or the no-child cleanup
0x403a61 after it. The session phase follows from the header and not the other way round: the
phase is `.starting` throughout the prepare code (`PrepareSite`), given that PID 1 enters the
launch with it (`LaunchStarting`). -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls

/-! ## Shared vocabulary -/

/-- The monitor's active attempt after the history `h`. -/
def Active (h : List Edge) (i : Nat) (q : Attempt) : Prop :=
  (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q

/-- The edge reports the call `c` of PID 1 while `q` is the active attempt. -/
structure CallStep (h : List Edge) (e : Edge) (c : Call) (i : Nat) (q : Attempt) : Prop where
  call : e.call = some c
  tid : c.tid = pid1
  active : Active h i q

/-- The session is still starting the request: no clock sample yet. -/
def PreClock (h : List Edge) : Prop :=
  ∃ keys j, (monAt installed h).session.phase = .starting keys j

/-- The program counter of the last site header PID 1 stood on: that of `s` if `s` is at a
header, else that of the latest earlier state of the history that is. It refines `siteAt`,
which keeps only the site. -/
def headerAt (h : List Edge) (s : KernelState) : Option (BitVec 64) :=
  if (enterSite s).isSome then some s.RIP
  else h.foldl (fun pc e => if (enterSite e.before).isSome then some e.before.RIP else pc) none

/-- PID 1 is in the prepare code of the launch: it entered the launch at 0x400eb5 and has not
reached the clock sample, the fork call or the no-child cleanup since. -/
def Prepare (h : List Edge) (s : KernelState) : Prop :=
  headerAt h s = some 0x400eb5

/-- `phase` holds `entry` as the saved entry of a pending or a blocked call. These are the two
phases from which `Edge.call` reports a call, on a reply and on a resume. -/
def Saved (phase : Task.Phase) (entry : SyscallEntry) : Prop :=
  phase = .syscall entry ∨ ∃ wait, phase = .blocked entry wait

/-- PID 1 is inside the call saved as `entry`, with number `nr`, at the launch site. -/
structure SavedCall (h : List Edge) (s : KernelState) (task : Task) (entry : SyscallEntry)
    (nr : Nat) : Prop where
  site : siteAt h s = .launch
  found : s.external.task? pid1 = some task
  saved : Saved task.phase entry
  number : (Engine.syscallNumber entry.context).toNat = nr

/-- The open file of a saved `read`, `write` or `close`. It is what `Edge.callFile` returns on
the reply to the pending call (the descriptor the first argument names) and on the resume of the
blocked call (the open file description the wait holds). -/
def savedFile (s : KernelState) (task : Task) (entry : SyscallEntry) : Option OpenFile :=
  match task.phase with
  | .blocked _ _ =>
    (task.heldWait.bind (·.references.head?)).bind s.external.openFiles.openFiles.get?
  | _ => descriptorFile? s pid1 ((Engine.syscallArguments entry.context).arg1.setWidth 32).toNat

/-- The numbers of PID 1's calls at the launch site: `read`, `write`, `close`, `fork`, `wait4`,
`kill`, `clock_nanosleep`, `pipe2`. `clock_gettime` (228) is at the deadlines site. -/
abbrev launchNumbers : List Nat := [0, 1, 3, 57, 61, 62, 230, 293]

/-- The `syscall` instructions of the eight wrappers those calls go through, in the order
`read`, `pipe2`, `write`, `fork`, `close`, `wait4`, `kill`, `clock_nanosleep`. -/
abbrev wrapperSyscalls : List Nat :=
  [0x4000ce, 0x400115, 0x40016e, 0x400214, 0x400232, 0x400270, 0x400295, 0x400349]

/-- The `ret` after each of those `syscall` instructions, where the call resumes. -/
abbrev wrapperRets : List Nat :=
  [0x4000d0, 0x400117, 0x400170, 0x400216, 0x400234, 0x400272, 0x400297, 0x40034b]

/-! ## Interface A/D: what one call edge supplies -/

/-- Where PID 1 is after the edge: back in a wrapper at its `ret`, running or parked, or still
inside a call that can block. -/
structure ParentAfter (e : Edge) : Prop where
  /-- Running in user mode, PID 1 is at a wrapper's `ret`. -/
  user : Control.selected e.after → e.after.RIP.toNat ∈ wrapperRets
  /-- On the processor in any phase, the live PC is inside a wrapper. -/
  live : e.after.external.current = some pid1 →
    e.after.RIP.toNat ∈ wrapperSyscalls ++ wrapperRets
  /-- Switched out after the return, the parked context is at a wrapper's `ret`. -/
  parked : ∀ task ctx, e.after.external.task? pid1 = some task → task.phase = .parked ctx →
    ctx.RIP.toNat ∈ wrapperRets
  /-- A call still in progress is `read`, `write`, `wait4` or `clock_nanosleep`. -/
  saved : ∀ task entry, e.after.external.task? pid1 = some task → Saved task.phase entry →
    (Engine.syscallNumber entry.context).toNat ∈ [0, 1, 61, 230]

/-- What a reply to PID 1 or a resume of PID 1 at the launch site supplies. Every field is a
statement about the edge `e` or about the history `h ++ [e]`; the cursor does not appear, since
no launch call moves it. Slice A derives `Effect installed h w e w` from these fields and the
invariant before the edge. -/
structure LaunchCall (h : List Edge) (e : Edge) : Prop where
  number : ∀ c, e.call = some c → c.nr ∈ launchNumbers
  /-- A `read` or a `write` acts on a pipe, so it is no input from and no output to a socket. -/
  files : ∀ c f, e.call = some c → c.nr ∈ [0, 1] → e.callFile c = some f →
    ∃ id, f.target = .pipe id
  /-- No socket event. -/
  quiet : e.events.filterMap installed.vsock.output = []
  /-- No request to the NSM. -/
  nsm : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests
  after : ParentAfter e
  low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte e.after a = none
  /-- The monitor accepts the call. -/
  valid : (monAt installed (h ++ [e])).valid = true
  pending : (monAt installed (h ++ [e])).session.pending.size < 8
  overflow : OverflowCleanup installed (h ++ [e]) e.after
  noFork : OverflowSeen h → ∀ c, e.call = some c → c.nr ≠ 57
  machine : Control.MachineControl (h ++ [e]) e.after
  attempts : AttemptRefinement installed (history (h ++ [e]))
  lifetime : ChildLifetime (h ++ [e]) e.after

/-- Slice A: the calls of the prepare code, which are `pipe2`, the input `write` and the input
`close`. -/
def PreClockCalls : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 →
    Prepare h s → LaunchCall h ⟨s, d, u, es⟩

/-- Slice D: the calls from the fork call on, which are `fork`, the parent's `close`,
`clock_nanosleep`, `kill`, `wait4`, the two `read`s, and the calls of `Request::cleanup`. -/
def PostForkCalls : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 →
    ¬ Prepare h s → LaunchCall h ⟨s, d, u, es⟩

/-- The claim, as stated by `LaunchParentCalls` in `Sub/ExecIsolation/LaunchOther.lean`. -/
def ParentCalls : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false → siteAt h s = .launch →
    (∀ t, actor s d = some t → t = pid1) → ¬ GateCase.Covered h s d →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    ∃ v, Effect installed h w ⟨s, d, u, es⟩ v ∧
      SitePolicy .launch (planned installed h w) (planned installed (h ++ [⟨s, d, u, es⟩]) v) ∧
      (installed.nsm.observe ⟨s, d, u, es⟩).1 = []

/-! ## Interface B: the attempt history across fork, kill, wait4 and the sink reads

A row relates the monitor `a` before the edge, its active attempt `q`, the call `c` with result
`n`, and the update `f` the monitor applies to the active attempt (`requestStep` in
`Spec/Gate/Observation.lean`). Its premises are the checks the monitor makes on that arm, so a
valid monitor after the edge supplies them. -/

/-- The monitor's update at a completed `fork`. -/
inductive ForkRow (e : Edge) (c : Call) (a : Monitor) (q : Attempt) (n : Int) :
    (Attempt → Attempt) → Prop
  | fork {keys j killAt replyAt} : a.session.phase = .forking keys j killAt replyAt → n ≠ 0 →
      q.t.isSome = true → q.child = none →
      ForkRow e c a q n fun x =>
        {x with child := if n > 0 then some ⟨n.toNat⟩ else none, parentFailed := decide (n < 0)}

/-- The monitor's checks on a `kill`: the target is this attempt's child, still PID 1's child
before the edge, signalled once and not yet waited for. -/
structure KillTarget (e : Edge) (c : Call) (q : Attempt) (tid : Tid) : Prop where
  child : q.child = some tid
  target : c.args.arg1 = BitVec.ofNat 64 tid.val
  signal : c.args.arg2 = 9
  first : q.kill = none
  unwaited : q.waited = none
  waitOk : q.waitFailed = false
  parent : ∃ p, e.before.external.process? tid.toProcessId = some p ∧
    p.parentThread = some pid1

/-- The monitor's update at a completed `kill`: after the deadline sleep, or in cleanup. -/
inductive KillRow (e : Edge) (c : Call) (a : Monitor) (q : Attempt) (n : Int) :
    (Attempt → Attempt) → Prop
  | deadline {tid keys j replyAt} : KillTarget e c q tid → q.cleanupNeeded = false →
      q.killSleep = true → a.session.phase = .collecting keys j replyAt →
      KillRow e c a q n fun x => {x with kill := some n}
  | cleanup {tid} : KillTarget e c q tid → q.cleanupNeeded = true →
      KillRow e c a q n fun x => {x with kill := some n, cleanupKilled := true}

/-- The monitor's update at a completed `wait4`: an error, or the child collected with its
status copied out. A result that is neither is a fatal input and leaves the attempts as they
were; it is no row. -/
inductive WaitRow (e : Edge) (c : Call) (a : Monitor) (q : Attempt) (n : Int) :
    (Attempt → Attempt) → Prop
  | failed : n < 0 → WaitRow e c a q n fun x => {x with waitFailed := true}
  | collected {tid status} : q.child = some tid → n = Int.ofNat tid.val →
      c.args.arg1 = BitVec.ofNat 64 tid.val → c.args.arg3 = 0 →
      memory e.after pid1 c.args.arg2.toNat 4 = some status →
      WaitRow e c a q n fun x => {x with waited := some (UInt32.ofNat (little status))}

/-- The monitor's checks on a `read` of a pipe that returns `bytes`: the child was collected
first and the count is positive. -/
structure SinkRead (e : Edge) (c : Call) (q : Attempt) (n : Int) (id : PipeId)
    (bytes : ByteArray) : Prop where
  file : ∃ f, e.callFile c = some f ∧ f.target = .pipe id
  result : 0 ≤ n
  waited : q.waited.isSome = true
  count : c.args.arg3 ≠ 0
  bytes : returnedBytes e c c.args.arg2 = some bytes

/-- The monitor's update at a completed `read` of a pipe: the marker, a chunk of the output, or
the end of the output. An interrupted or failed read leaves the attempts as they were; it is no
row. -/
inductive ReadRow (e : Edge) (c : Call) (a : Monitor) (q : Attempt) (n : Int) :
    (Attempt → Attempt) → Prop
  | marker {id bytes} : SinkRead e c q n id bytes → q.pipes[2]? = some id → q.marker = none →
      bytes.size ≤ 1 → ReadRow e c a q n fun x => {x with marker := some bytes}
  | output {id bytes marker} : SinkRead e c q n id bytes → q.pipes[1]? = some id →
      q.drained = false → q.marker = some marker → 0 < n →
      ReadRow e c a q n fun x => {x with output := x.output ++ bytes}
  | eof {id bytes marker k} : SinkRead e c q n id bytes → q.pipes[1]? = some id →
      q.drained = false → q.marker = some marker → n = 0 → q.kill = some k → (k = 0 ∨ k = -3) →
      ReadRow e c a q n fun x => {x with drained := true}

/-- With a child outstanding after the edge, PID 1 running in user mode is inside the child
window. Slice D has it from the wrapper's `ret` (`ParentAfter.user`). -/
def ParentInWindow (h : List Edge) (e : Edge) : Prop :=
  ∀ tid, outstandingChild (h ++ [e]) = some tid → e.after.external.current = some pid1 →
    (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true →
    ChildWindow e.after.RIP.toNat

/-- A transport of slice B: across an edge that completes call number `nr` of PID 1 with result
`n`, on which the monitor stays valid and updates the active attempt by a row of `Row`, the
attempt history and the child's lifetime hold of the extended history. -/
def Transport (nr : Nat)
    (Row : Edge → Call → Monitor → Attempt → Int → (Attempt → Attempt) → Prop) : Prop :=
  ∀ {h s w d u es c n i q f}, Invariant installed h s w → Engine.step P s d = .next u es →
    CallStep h ⟨s, d, u, es⟩ c i q → c.nr = nr → c.result = some n →
    Row ⟨s, d, u, es⟩ c (monAt installed h) q n f →
    (monAt installed (h ++ [⟨s, d, u, es⟩])).attempts = (monAt installed h).attempts.modify i f →
    (monAt installed (h ++ [⟨s, d, u, es⟩])).valid = true →
    ParentInWindow h ⟨s, d, u, es⟩ →
    AttemptRefinement installed (history (h ++ [⟨s, d, u, es⟩])) ∧
      ChildLifetime (h ++ [⟨s, d, u, es⟩]) u

/-- `fork` (57): the child's tid enters the attempt, or the failure is recorded. -/
def ForkAttempts : Prop := Transport 57 ForkRow

/-- `kill` (62): the result enters the attempt, which cuts the child's projection. -/
def KillAttempts : Prop := Transport 62 KillRow

/-- `wait4` (61): the status enters the attempt and the child is no longer outstanding, or the
failure is recorded. -/
def WaitAttempts : Prop := Transport 61 WaitRow

/-- `read` (0) of the marker pipe or of the output pipe. -/
def SinkReadAttempts : Prop := Transport 0 ReadRow

/-! ## Interface C: the monitor's stage and the arguments at PID 1's saved call

Each statement is at a state `s` of the history induction in which PID 1 holds a saved call at
the launch site. The edge that replies to the call or resumes it reports exactly this entry
(`Edge.call`), so these are the facts the monitor checks before the edge. -/

/-- A saved call at the launch site belongs to an active attempt. -/
def LaunchActive : Prop :=
  ∀ {h s w task entry nr}, Invariant installed h s w → SavedCall h s task entry nr →
    ∃ i q, Active h i q

/-- From the fork call on, PID 1's launch calls are `read`, `close`, `fork`, `wait4`, `kill` and
`clock_nanosleep`. -/
def PostForkNumbers : Prop :=
  ∀ {h s w task entry nr}, Invariant installed h s w → SavedCall h s task entry nr →
    ¬ Prepare h s → nr ∈ [0, 3, 57, 61, 62, 230]

/-- From the fork call on, the active attempt has its clock sample. The monitor then treats a
`close` as it treats any other descriptor call. -/
def PostForkSampled : Prop :=
  ∀ {h s w task entry nr i q}, Invariant installed h s w → SavedCall h s task entry nr →
    ¬ Prepare h s → Active h i q → q.t.isSome = true

/-- Slice A: a saved call of the prepare code is a `pipe2`, the input `write` or the input
`close`, and the session is starting the request. With it the per-number statements below hold
vacuously in the prepare code for the numbers 0, 57, 61, 62 and 230, and
`monAt_starting_invariants` gives the active attempt there. -/
def PrepareSite : Prop :=
  ∀ {h s w task entry nr}, Invariant installed h s w → SavedCall h s task entry nr →
    Prepare h s → PreClock h ∧ nr ∈ [1, 3, 293]

/-- PID 1 enters the launch at 0x400eb5 with the session starting the request. The main proof has the
starting phase only backwards, from the accepted first `pipe2`; forwards it comes from the
request's decryption (`Receive.request_read_return`) and the return of that phase to
`gate_main`. `PrepareSite` assumes it. -/
def LaunchStarting : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400eb5 → PreClock h

/-- `fork` (0x4037a5): the session is forking, the clock sample is recorded and no child exists
yet. -/
def ForkSite : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 57 →
    ∃ i q keys j killAt replyAt, Active h i q ∧
      (monAt installed h).session.phase = .forking keys j killAt replyAt ∧
      q.t.isSome = true ∧ q.child = none

/-- `close` after the fork (0x4037d9, 0x4037fd, 0x403821, and 0x4004c7 in cleanup): an open
descriptor it names is a pipe end, so the close reaches no socket. -/
def ParentCloseSite : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 3 → ¬ Prepare h s →
    ∀ file, savedFile s task entry = some file → ∃ id, file.target = .pipe id

/-- `clock_nanosleep` (0x403849): the session waits to kill, and the call sleeps on the
monotonic clock to the absolute kill deadline of the attempt's clock sample. -/
def SleepSite : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 230 →
    ∃ keys j k r i q t killAt replyAt, Active h i q ∧
      (monAt installed h).session.phase = .waitingToKill keys j k r ∧ q.t = some t ∧
      requestDeadlines t (monAt installed h).session.lifetimeMs = some (killAt, replyAt) ∧
      (Engine.syscallArguments entry.context).arg1 = 1 ∧
      (Engine.syscallArguments entry.context).arg2 = 1 ∧
      timespec s (Engine.syscallArguments entry.context).arg3 = some killAt

/-- `kill` (0x403860, and 0x40041a in cleanup): the target is the attempt's child and the signal
is SIGKILL. The invariant carries this already, as `KillCut.pending`. -/
def KillSite : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 62 →
    ActiveKillTarget installed h s (Engine.syscallArguments entry.context).arg1 ∧
      (Engine.syscallArguments entry.context).arg2 = 9

theorem killSite : KillSite := fun inv call =>
  inv.endpoint.refined.kill.pending _ _ call.found call.saved call.number

/-- `wait4` (0x403895, and 0x400446 in cleanup): it waits for the attempt's child with no
options. -/
def WaitSite : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SavedCall h s task entry 61 →
    ∃ i q tid, Active h i q ∧ q.child = some tid ∧
      (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
      (Engine.syscallArguments entry.context).arg3 = 0

/-- `read` while the attempt has no marker (0x4038d7): the child is collected and the call reads
one byte from the marker pipe. -/
def MarkerReadSite : Prop :=
  ∀ {h s w task entry i q}, Invariant installed h s w → SavedCall h s task entry 0 →
    Active h i q → q.marker = none →
    ∃ file id status, savedFile s task entry = some file ∧ file.target = .pipe id ∧
      q.pipes[2]? = some id ∧ q.waited = some status ∧
      (Engine.syscallArguments entry.context).arg3 = 1

/-- After the marker read, PID 1 reads the output pipe into the reply record at
`0x5510fa + offset` while `offset < 0x3618` (caller `0x405781`), or into the discard buffer
(`0x403954` and the full-record arm of `0x405781`). The pipe is not drained yet, and the kill has
returned 0 or ESRCH. -/
def OutputReadSite : Prop :=
  ∀ {h s w task entry i q marker}, Invariant installed h s w → SavedCall h s task entry 0 →
    Active h i q → q.marker = some marker →
    ∃ file id status k, savedFile s task entry = some file ∧ file.target = .pipe id ∧
      q.pipes[1]? = some id ∧ q.waited = some status ∧
      (Engine.syscallArguments entry.context).arg3 ≠ 0 ∧ q.drained = false ∧
      q.kill = some k ∧ (k = 0 ∨ k = -3)

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
