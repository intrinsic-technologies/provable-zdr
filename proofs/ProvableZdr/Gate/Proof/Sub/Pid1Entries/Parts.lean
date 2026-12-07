import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor

/-! # Parts of the read-section walk

`LoadArrival` and `WeightsArrival` (`Carrier.lean`) come from one forward invariant over the read
section `0x400b5d .. 0x400d21`, the read wrapper `0x4000c0 .. 0x4000d0` and PID 1's saved read
entry. Its step splits by the kind of edge:

* a selected PID-1 instruction (the run rows);
* an edge that completes or blocks PID 1's wire `read` (`ReadEdge`);
* every other edge (`IdleFrame`).

This file fixes the facts exchanged between the three: the trace facts `Trail`, the monitor
relation `Fed`, the facts at a pending read (`HeaderPending`, `BodyPending`) and at its return
(`HeaderRet`, `BodyRet`), and the statements `IdleFrame`, `ReadEdge` and `WalkGoal`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire

/-- The monitor's session is the origin's session, emptied, after the bytes `A`, and `A` is what
PID 1 read from the session socket since the origin. -/
def Fed (h0 h : List Edge) (A : ByteArray) : Prop :=
  (monAt installed h).session =
    Spec.Gate.step {(monAt installed h0).session with pending := .empty} (.wire A) ∧
  Contracts.Reply.readsOf installed h = Contracts.Reply.readsOf installed h0 ++ A

/-- The monitor's session is the origin's session with `A` pending: nothing dispatched yet. `A`
is what PID 1 read from the session socket since the origin. -/
def Buffered (h0 h : List Edge) (A : ByteArray) : Prop :=
  (monAt installed h).session = {(monAt installed h0).session with pending := A} ∧
  Contracts.Reply.readsOf installed h = Contracts.Reply.readsOf installed h0 ++ A

/-- An edge on which PID 1 completes no session read adds nothing to the bytes read. -/
theorem reads_snoc_none {h : List Edge} {e : Edge}
    (none : Contracts.Reply.rxc installed e = none) :
    Contracts.Reply.readsOf installed (h ++ [e]) = Contracts.Reply.readsOf installed h := by
  rw [Contracts.Reply.readsOf_snoc, none]
  exact ByteArray.append_empty

/-- An edge that records no call adds nothing to the bytes read. -/
theorem reads_snoc_nocall {h : List Edge} {e : Edge} (noCall : e.call = none) :
    Contracts.Reply.readsOf installed (h ++ [e]) = Contracts.Reply.readsOf installed h :=
  reads_snoc_none (by unfold Contracts.Reply.rxc; rw [noCall]; rfl)

/-- Trace facts of the walk: `(h, s)` lies after the origin `(h0, s0)`, still inside the read
site, with no child outstanding; the origin's session has nothing pending. -/
structure Trail (h0 : List Edge) (s0 : KernelState) (w0 : Cursor) (h : List Edge)
    (s : KernelState) : Prop where
  since : Since h0 s0 w0 h s
  site : siteAt h s = .readFrame
  noChild : outstandingChild h = none
  fresh : (monAt installed h0).session.pending = .empty

/-- The CALL on top of the call stack was executed at `pc`. -/
def Caller (h : List Edge) (pc : Nat) : Prop :=
  ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = pc

/-! ### Facts at a pending wire read and at its return -/

/-- A header read is pending: `A` (fewer than 8 bytes) has been read and buffered, and `r13`
counts the bytes still missing. -/
def HeaderPending (h0 h : List Edge) (ctx : Machine.ThreadContext) : Prop :=
  ∃ A : ByteArray, Buffered h0 h A ∧ A.size < 8 ∧ (ctx.get .r13).toNat + A.size = 8

/-- A header read has returned `rax`: unchanged on `-EINTR`, with `A` still in the header
buffer; on a positive count the returned bytes `bs` have been fed to the monitor and lie behind
`A` in the header buffer. -/
def HeaderRet (h0 h : List Edge) (s : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  ∃ A : ByteArray, A.size < 8 ∧ (ctx.get .r13).toNat + A.size = 8 ∧
    ((ctx.get .rax).toInt = -4 → Buffered h0 h A ∧ (0 < A.size → bytesAt s 0x44bfa8 A)) ∧
    (0 < (ctx.get .rax).toInt → ∃ bs : ByteArray, bs.size = (ctx.get .rax).toNat ∧
      Fed h0 h (A ++ bs) ∧ bytesAt s 0x44bfa8 (A ++ bs))

/-- A body read is pending: the header `lead t n` was accepted in the origin's phase, `copied`
(fewer than `n` bytes) of the body is buffered, `r12` holds the kind, `r14` the length and `r15`
counts the bytes still missing. -/
def BodyPending (h0 h : List Edge) (ctx : Machine.ThreadContext) : Prop :=
  ∃ (t : UInt8) (n : Nat) (copied : ByteArray),
    Buffered h0 h ((ReadPart.body t n).lead ++ copied) ∧
    lengthOk (monAt installed h0).session.phase t n = true ∧ n < 2^32 ∧ copied.size < n ∧
    ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧ ctx.get .r14 = BitVec.ofNat 64 n ∧
    (ctx.get .r15).toNat + copied.size = n

/-- A body read has returned `rax`: unchanged on `-EINTR`, with `copied` still in the receive
buffer; on a positive count the returned bytes `bs` have been fed to the monitor and lie behind
`copied` in the receive buffer. -/
def BodyRet (h0 h : List Edge) (s : KernelState) (ctx : Machine.ThreadContext) : Prop :=
  ∃ (t : UInt8) (n : Nat) (copied : ByteArray),
    lengthOk (monAt installed h0).session.phase t n = true ∧ n < 2^32 ∧ copied.size < n ∧
    ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧ ctx.get .r14 = BitVec.ofNat 64 n ∧
    (ctx.get .r15).toNat + copied.size = n ∧
    ((ctx.get .rax).toInt = -4 → Buffered h0 h ((ReadPart.body t n).lead ++ copied) ∧
      (0 < copied.size → bytesAt s 0x4510c0 copied)) ∧
    (0 < (ctx.get .rax).toInt → ∃ bs : ByteArray, bs.size = (ctx.get .rax).toNat ∧
      Fed h0 h ((ReadPart.body t n).lead ++ (copied ++ bs)) ∧
      bytesAt s 0x4510c0 (copied ++ bs))

/-! ### Edges that are neither a selected PID-1 instruction nor a PID-1 call -/

/-- What an idle edge leaves alone. -/
structure Idle (h : List Edge) (e : Edge) : Prop where
  quiet : e.events.filterMap installed.vsock.output = []
  session : (monAt installed (h ++ [e])).session = (monAt installed h).session
  fileBytes : (monAt installed (h ++ [e])).fileBytes = (monAt installed h).fileBytes
  bytes : ∀ a, Control.gateByte e.after a = Control.gateByte e.before a
  files : ∀ off, Receive.ModelFileReady e.before off → Receive.ModelFileReady e.after off
  child : outstandingChild (h ++ [e]) = none
  stack : callStack (h ++ [e]) = callStack h
  visible : ∀ ctx, Control.scrubContext e.after = some ctx → Control.scrubContext e.before = some ctx
  carried : ∀ task entry, e.after.external.task? pid1 = some task →
    Coverage.Carries task.phase entry →
    ∃ old, e.before.external.task? pid1 = some old ∧ Coverage.Carries old.phase entry
  /-- The whole monitor is as it was, but for its position. -/
  monitor : monAt installed (h ++ [e]) = {monAt installed h with pos := (monAt installed h).pos + 1}

/-- With no child outstanding, an accepted edge that is not a selected PID-1 instruction and
records no call is idle. -/
def IdleFrame : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → outstandingChild h = none →
    Engine.step P s d = .next u es → (∀ i, d = .run i → ¬ Control.selected s) →
    (Edge.mk s d u es).call = none → Idle h ⟨s, d, u, es⟩

/-! ### The edge of PID 1's wire read -/

/-- A reply or resume edge of PID 1's `read` (number 0) while a wire read is pending keeps the
trail; the saved entry either stays pending with its facts, or completes with the facts of the
return. -/
def ReadEdge : Prop :=
  ∀ {h s w d u es c task entry h0 s0 w0},
    Invariant installed h s w → MachineInv s → Engine.step P s d = .next u es →
    (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
    Trail h0 s0 w0 h s →
    Trail h0 s0 w0 (h ++ [⟨s, d, u, es⟩]) u ∧
    (HeaderPending h0 h entry.context →
      (∀ task', u.external.task? pid1 = some task' → Coverage.Carries task'.phase entry →
        HeaderPending h0 (h ++ [⟨s, d, u, es⟩]) entry.context) ∧
      (∀ v, Control.scrubContext u = some (entry.complete v) →
        HeaderRet h0 (h ++ [⟨s, d, u, es⟩]) u (entry.complete v))) ∧
    (BodyPending h0 h entry.context →
      (∀ task', u.external.task? pid1 = some task' → Coverage.Carries task'.phase entry →
        BodyPending h0 (h ++ [⟨s, d, u, es⟩]) entry.context) ∧
      (∀ v, Control.scrubContext u = some (entry.complete v) →
        BodyRet h0 (h ++ [⟨s, d, u, es⟩]) u (entry.complete v)))

/-! ### What the walk delivers -/

/-- While a wire read called from the header loop (`0x400b79`) or the body loop (`0x400ceb`)
is pending, its facts hold. -/
def PendingRead : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → s.external.task? pid1 = some task →
    Coverage.Carries task.phase entry →
    (Caller h ReleasePC.headerRead → ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ HeaderPending h0 h entry.context) ∧
    (Caller h ReleasePC.bodyRead → ∃ h0 s0 w0, Trail h0 s0 w0 h s ∧ BodyPending h0 h entry.context)

/-- The walk: from the idle frame and the read edge, the arrivals at LOAD and WEIGHTS and the
facts at every pending wire read. -/
def WalkGoal : Prop :=
  IdleFrame → ReadEdge → LoadArrival ∧ WeightsArrival ∧ PendingRead

end ProvableZdr.Gate.Proof.Pid1Entries
