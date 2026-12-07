import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentWriteFd
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.KernelEffects
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents

/-! # What a serving edge emits on the session socket

After the boot ingress `0x400b56` (`Sub.Pid1FdSources.Activated`), an edge that keeps the session
descriptor live (`ch.fd = 1`) emits, as PID 1, no close of the session socket, and stream bytes (on
any socket) only from a completed `write` (`Emits`). Only PID-1 operations matter for the
observed channel: `channels` treats another actor's close or stream as invalid and keeps its route
and session bytes.

* `servingOutputs_of` assembles the per-edge fact `ServingOutputs`. An instruction emits at most its
  trap (`runEvents`), a scheduling decision emits nothing (`scheduleEvents`), and network, trigger
  and reap decisions have no actor. A PID-1 reply or resume completes an observed call
  (`CallOutputs n`, one obligation per call number in `servingNumbers`, `ServingNumber`) or is a
  call-less continuation (`ContinuationQuiet`).
* Consumers: `SessionRoute.lean` (the route survives, from `Emits.noClose`) and
  `frame_raw_quiet` (no stream bytes between entering a send and its frame call, from
  `Emits.streams`).
* Obligations: `SessionOutputsKernel.lean` (close, fork, wait4, kill, pipe2, the numbers and the
  continuation) and `SessionOutputsSeed.lean` (read, write, open, mmap, ioctl, pause,
  clock_gettime, clock_nanosleep, getrandom). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- PID 1's call numbers after the boot ingress. -/
def servingNumbers : List Nat := [0,1,2,3,9,16,34,57,61,62,228,230,293,318]

/-- What an edge emits: no close of the session socket, and stream bytes (on any socket) only from
a completed `write`. -/
structure Emits (es : List Event) (call : Option Call) (ch : SessionFd) : Prop where
  noClose : SocketOp.close ch.socket ∉ es.filterMap installed.vsock.output
  streams : ∀ id bs, SocketOp.stream id bs ∈ es.filterMap installed.vsock.output →
    ∃ c, call = some c ∧ c.nr = 1

/-- An accepted edge after the boot ingress that keeps the session descriptor live. -/
structure ServingEdge (h : List Edge) (s : KernelState) (w : Cursor) (d : Decision)
    (u : KernelState) (es : List Event) (ch : SessionFd) : Prop where
  inv : Invariant installed h s w
  src : SourceFacts h s
  active : Sub.Pid1FdSources.Activated h
  one : ch.fd = 1
  step : Engine.step P s d = .next u es
  before : ch.live installed s
  after : ch.live installed u
  /-- PID 1's context (running, or the issuing context of its saved call) is on the serving spans
  (`session_origin`). -/
  onRow : OnSendRow h s

/-- The assembled per-edge fact. -/
def ServingOutputs : Prop :=
  ∀ {h s w d u es} {ch : SessionFd}, ServingEdge h s w d u es ch →
    (Edge.mk s d u es).actor = some pid1 → Emits es (Edge.mk s d u es).call ch

/-- The obligation for PID-1 call number `n`: a reply or resume that completes it. -/
def CallOutputs (n : Nat) : Prop :=
  ∀ {h s w d u es c} {ch : SessionFd}, ServingEdge h s w d u es ch →
    ((∃ a, d = .reply a ∧ s.external.current = some pid1) ∨ ∃ a, d = .resume pid1 a) →
    (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = n → Emits es (some c) ch

/-- A PID-1 reply without an observed call (an `exiting`, `exec` or `starting` continuation) emits
no VSOCK event after the boot ingress. -/
def ContinuationQuiet : Prop :=
  ∀ {h s w a u es} {ch : SessionFd}, ServingEdge h s w (.reply a) u es ch →
    s.external.current = some pid1 → (Edge.mk s (.reply a) u es).call = none →
    es.filterMap installed.vsock.output = []

/-- After the boot ingress PID 1 completes only calls in `servingNumbers` (no `socket`/`connect`:
their issuing PCs are on no serving span). -/
def ServingNumber : Prop :=
  ∀ {h s w d u es c} {ch : SessionFd}, ServingEdge h s w d u es ch →
    (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ∈ servingNumbers

theorem Emits.of_quiet {es call ch} (quiet : es.filterMap installed.vsock.output = []) :
    Emits es call ch :=
  ⟨by rw [quiet]; simp, fun _ _ mem => by rw [quiet] at mem; cases mem⟩

/-- A PID-1 instruction emits no VSOCK event. -/
theorem run_quiet {s u i es} (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es)
    (actor : (Edge.mk s (.run i) u es).actor = some pid1) :
    es.filterMap installed.vsock.output = [] := by
  have current : s.external.current = some pid1 := by simpa [Edge.actor] using actor
  rcases Extra.EngineReplay.runEvents mi current step with nil | ⟨trap, rfl⟩
  · rw [nil]; rfl
  · simp [installed, vsockAPI]

theorem servingOutputs_of (number : ServingNumber) (cont : ContinuationQuiet)
    (calls : ∀ n ∈ servingNumbers, CallOutputs n) : ServingOutputs := by
  intro h s w d u es ch edge actor
  have mi := edge.src.machine
  cases d with
  | run i => exact .of_quiet (run_quiet mi edge.step actor)
  | schedule t => exact .of_quiet (by rw [Extra.EngineReplay.scheduleEvents mi edge.step]; rfl)
  | network id event => simp [Edge.actor] at actor
  | trigger id answers => simp [Edge.actor] at actor
  | externalPipeEnd _ => simp [Edge.actor] at actor
  | reapExternal pid => simp [Edge.actor] at actor
  | reply answers =>
    have current : s.external.current = some pid1 := by simpa [Edge.actor] using actor
    cases seen : (Edge.mk s (.reply answers) u es).call with
    | none => exact .of_quiet (cont edge current seen)
    | some c =>
      have tid : c.tid = pid1 :=
        Option.some.inj ((call_actor seen).symm.trans (show Proof.actor s (.reply answers) = some pid1 from current))
      exact calls c.nr (number edge seen tid) edge (.inl ⟨answers, rfl, current⟩) seen tid rfl
  | resume tid answers =>
    have same : tid = pid1 := by simpa [Edge.actor] using actor
    subst same
    obtain ⟨c, seen, owner⟩ := Files.resumed_call edge.step
    rw [seen]
    exact calls c.nr (number edge seen owner) edge (.inr ⟨answers, rfl⟩) seen owner rfl

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
