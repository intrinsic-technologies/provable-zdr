import ProvableZdr.Gate.Proof.Machine.Extra.CallWriteBounds
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Step
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Rsp
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Machine.PrefixFromInv
import ProvableZdr.Gate.Proof.Invocation
import ProvableZdr.Gate.Proof.ScrubProgress

/-! # Rows of the "kept since" engine: statements

A row names anchor positions of PID 1, a set of live positions, some registers and some
intervals of PID 1's BSS. `Row.Holds` says: whenever PID 1 is at a live position, there is an
earlier edge on which PID 1 executed an anchor instruction, and since the end of that edge the
registers and the bytes have not changed, PID 1 has stayed on the row, and it has executed no
anchor instruction again. The anchor instruction is the one that establishes the fact (a store,
a load, a branch, a RET), so the consumer reads the value off that one edge. A crypto CALL
establishes its fact when it returns: a position in `returns` makes PID 1's step back from that
call the anchor edge, so the snapshot has what the call wrote.

This file has the definitions only, so that consumers can state `r.Holds h s` as a hypothesis.
It imports nothing above `Machine/Extra.lean`. The engine is `Row.holds_of_parts`
(`Sub/Kept/Engine.lean`):

```
theorem Row.holds_of_parts (r : Row) (closed : r.closed = true)      -- `decide +kernel`
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (calls : ∀ p ∈ r.live, CallMisses r p)
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : r.Holds h s
```

A position is a span: an interval of gate PCs and the CALL sites of the top live frames.
`r.closed : Bool` (`Sub/Kept/Check.lean`) checks:
* every measured predecessor of a live position is live, an anchor, or dead. Predecessors are
  taken in the graph of positions: an ordinary successor or a syscall continuation keeps the
  CALL sites, a CALL adds its own PC in front, a RET or a crypto return drops the first one. A
  RET into the continuation of a CALL comes from a RET instruction of the function that CALL
  entered;
* no anchor is a SYSCALL or a crypto CALL (a crypto CALL goes in `returns`), and the entry point
  is not live;
and, for every live position,
* the instruction's store misses `bytes`: a fixed address by its interval, a push or a store
  through `%rsp` by `Sub.Pid1Stack.rspRange`, a pointer store by the object of its row in the
  provenance table when that object has a fixed address. A PC in `byHand` is exempt and takes
  `OwnStepKeeps` instead;
* the instruction assigns no register of `regs`. A SYSCALL assigns `rax`, `rcx`, `r11`; a crypto
  CALL keeps only `rbx`, `rbp`, `r12`–`r15` and `rsp`;
* at a crypto CALL the bytes lie at or above the callee's entry `%rsp`.
A row that is not true fails the check.

`dead` positions are positions PID 1 never occupies (`Never`), by a proof the consumer gives.
They let a row leave out the arms of a function that the activation at hand does not take: a
predecessor that lies in such an arm is listed as dead. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

namespace Sub.Kept

/-- A set of PID-1 positions: the gate PCs `lo ≤ pc ≤ hi` under the CALL sites `chain` of the top
live frames, innermost first. An empty chain puts no condition on the stack. -/
structure Span where
  lo : Nat
  hi : Nat
  chain : List Nat := []
  deriving DecidableEq, Repr

/-- The single PC `pc` under `chain`. -/
abbrev Span.at (pc : Nat) (chain : List Nat := []) : Span := ⟨pc, pc, chain⟩

structure Row where
  /-- The instructions that establish the fact. The snapshot is the state after PID 1's own step
  at one of them. Several anchors cover a join. -/
  anchors : List Span
  /-- Where the row is claimed. Exits are not listed. An anchor may be live too. -/
  live : List Span
  /-- Positions PID 1 never occupies (`Never`). -/
  dead : List Span := []
  /-- Crypto CALL sites whose return is an anchor: the snapshot is the state after PID 1's step
  back from that call into the gate text. -/
  returns : List Span := []
  /-- Registers no instruction at a live position assigns. -/
  regs : List X86.Syntax.Reg := []
  /-- Intervals `[lo, hi)` of PID 1's BSS no instruction or call at a live position writes. -/
  bytes : List (Nat × Nat) := []
  /-- PCs whose store bound comes from a lemma (`OwnStepKeeps`), not from the tables. -/
  byHand : List Nat := []

/-- The CALL sites of the live frames, innermost first. -/
noncomputable def callSites (h : List Edge) : List Nat :=
  (callStack h).map fun f => f.edge.before.RIP.toNat

/-- The context is in the span: its PC, and the top live frames come from these CALLs. -/
def onSpan (h : List Edge) (ctx : ThreadContext) (p : Span) : Prop :=
  p.lo ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ p.hi ∧ p.chain <+: callSites h

/-- PID 1's context: visible (running or parked), or the issuing context of its saved call. -/
def Here (s : KernelState) (ctx : ThreadContext) : Prop :=
  Control.scrubContext s = some ctx ∨ ∃ task entry, s.external.task? pid1 = some task ∧
    Coverage.Carries task.phase entry ∧ ctx = Pid1Prov.savedIssueContext entry

/-- The addresses of the row's bytes. -/
def Row.Q (r : Row) (a : Nat) : Prop := ∃ p ∈ r.bytes, p.1 ≤ a ∧ a < p.2

/-- The edge `e0` after the history `h0` is an anchor step of the row: PID 1's own instruction
at an anchor position (a measured gate PC), or its step back into the gate text from the crypto
CALL `e` made at a `returns` position. In the second case `e` is the edge of the top live frame of
`h0`. -/
def Row.Anchored (r : Row) (h0 : List Edge) (e0 : Edge) : Prop :=
  (ReleasePC.reached e0.before.RIP.toNat = true ∧
    ∃ p ∈ r.anchors, onSpan h0 (ThreadContext.capture e0.before) p) ∨
  ∃ p ∈ r.returns, ∃ pre e suf im ret, h0 = pre ++ e :: suf ∧ CryptoCall im e ret ∧
    callStack h0 = ⟨e, 5⟩ :: callStack pre ∧ onSpan pre (ThreadContext.capture e.before) p ∧
    Control.LiveCrypto h0 e0.before ∧ e0.after.RIP = BitVec.ofNat 64 ret

/-- The fact at one context of PID 1, whose register values are `val`: an earlier edge `e0` on
which PID 1 made an anchor step, and the registers and the bytes are those at the end of `e0`.
Since `e0`:
* PID 1 has stayed on the row: at the source of every later edge its context, while in the
  measured gate text, is at a live or anchor position (inside a crypto call it is outside that
  text);
* PID 1 has made no anchor step: `e0` is its last one. -/
def Row.Since (r : Row) (h : List Edge) (s : KernelState) (val : X86.Syntax.Reg → BitVec 64) :
    Prop :=
  ∃ h0 e0 w0 rest i, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
    e0.decision = .run i ∧ Control.selected e0.before ∧ r.Anchored h0 e0 ∧
    (∀ reg ∈ r.regs, val reg = e0.after.regValue reg) ∧
    (∀ a, r.Q a → Control.gateByte s a = Control.gateByte e0.after a) ∧
    (∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) ∧
    ∀ pre x post j, rest = pre ++ x :: post → x.decision = .run j → Control.selected x.before →
      ¬ r.Anchored (h0 ++ e0 :: pre) x

/-- The row's fact at every live position of PID 1. -/
def Row.Holds (r : Row) (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → (∃ p ∈ r.live, onSpan h ctx p) → r.Since h s ctx.get

/-- The record parts the engine reads at one source. From `src : SourceFacts h s` they are
`src.machine`, `src.extra.prefixData src.machine`, `src.extra.noKvmDevice`, `src.extra.liveFrames`,
`src.extra.stack`, `src.extra.stop`, `src.extra.pid1Frames`. -/
structure Parts (h : List Edge) (s : KernelState) : Prop where
  machine : MachineInv s
  prefixData : PrefixData s.external
  noKvm : NoKvmDevice s.external
  liveFrames : LiveFrames h s
  stack : Census.StackSwitchR12 h s
  stop : Extra.KernelStop h s
  frames : Sub.Pid1Stack.Pid1Frames h s
  /-- The PID-1 table. It becomes a conjunct of `Pid1Frames` when the carrier lands; this field
  goes away then. -/
  table : Sub.Pid1Table.SelectedRow h s ∧ Sub.Pid1Table.SavedRows h s
  writes : Extra.Pid1CallWrites h s

/-- PID 1 is never in the span. -/
def Never (p : Span) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
    ∀ ctx, Here s ctx → ¬ onSpan h ctx p

/-- A store bound proved by hand: PID 1's own instruction at `pc`, at a live position, keeps the
bytes. -/
def OwnStepKeeps (r : Row) (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
    s.RIP.toNat = pc → (∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) →
    Engine.step P s (.run i) = .next u es →
    ∀ a, r.Q a → Control.gateByte u a = Control.gateByte s a

/-- The buffer object of a call issued at a live position. At a SYSCALL site the kernel's
copy-out for the saved call misses the bytes, in the two forms `avoidRel_nonPid1Run` takes. At a
crypto CALL site the output of the invocation misses the bytes. Each field is vacuous at a
position of the other kinds. -/
structure CallMisses (r : Row) (p : Span) : Prop where
  pending : ∀ {h s w}, Invariant installed h s w → Parts h s →
    ∀ call : KernelData.PendingSyscall s.external pid1,
      onSpan h (Pid1Prov.savedIssueContext call.entry) p →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context)
  blocked : ∀ {h s w}, Invariant installed h s w → Parts h s →
    ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      onSpan h (Pid1Prov.savedIssueContext entry) p → PrefixResume.WaitWriteDisjoint r.Q pid1 wait
  crypto : ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
    CryptoCall im e ret → onSpan h (ThreadContext.capture e.before) p →
    ∀ a, r.Q a → ¬ CryptoBridge.inRange (im.output e.after) a

/-- `CallMisses` whose three obligations also see `Parts` at the source of every earlier edge of
the history (the engine has them at each use). A buffer bound proved from a fact at an earlier
edge, e.g. a value kept in a register or slot since an anchor, fits here. -/
structure CallMissesP (r : Row) (p : Span) : Prop where
  pending : ∀ {h s w}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
    ∀ call : KernelData.PendingSyscall s.external pid1,
      onSpan h (Pid1Prov.savedIssueContext call.entry) p →
      AvoidRel.SyscallWriteDisjoint r.Q s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context)
  blocked : ∀ {h s w}, Invariant installed h s w → Parts h s →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
    ∀ task entry wait, s.external.task? pid1 = some task → task.phase = .blocked entry wait →
      onSpan h (Pid1Prov.savedIssueContext entry) p → PrefixResume.WaitWriteDisjoint r.Q pid1 wait
  crypto : ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
    (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
    CryptoCall im e ret → onSpan h (ThreadContext.capture e.before) p →
    ∀ a, r.Q a → ¬ CryptoBridge.inRange (im.output e.after) a

/-- Every `CallMisses` is a `CallMissesP`. -/
theorem CallMisses.toP {r : Row} {p : Span} (c : CallMisses r p) : CallMissesP r p :=
  ⟨fun inv parts _ => c.pending inv parts, fun inv parts _ => c.blocked inv parts,
    fun inv parts _ => c.crypto inv parts⟩

end Sub.Kept
end ProvableZdr.Gate.Proof
