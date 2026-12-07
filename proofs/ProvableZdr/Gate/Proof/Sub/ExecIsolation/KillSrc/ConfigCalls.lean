import ProvableZdr.Gate.Proof.Sub.Kept.CallsCarrier
import ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
import ProvableZdr.Gate.Proof.Sub.Kept.IoctlSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoApartSrc
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CryptoStoreBounds
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.KillSrc.EngineZ
import ProvableZdr.Gate.Proof.Sub.Kept.R14Rows

/-! # PID 1's call buffers miss CONFIG

Adapted from `Sub/Kept/SaveCallsIssue.lean` and `saveCrypto_of`/`phaseSaveApart_of`
(`Sub/Kept/SaveCalls.lean`) and proved directly here for any byte set `Q`
inside CONFIG `[0x44e008, 0x44e040)` instead of the saved-`%r14` slot. The changes: the bound
lemmas (`not_cfg`, `clear`, `cfg_not_all`) compare with CONFIG, and the NSM request and
wait-status bounds name it.
Every copy-out buffer lies below CONFIG or at/above its end:
* the gate_phase stack buffers (clock and discard at 0x447bb0.., random at 0x4479f0, NSM request at
  0x447a50) and the stack buffers of gate_main and the cleanup (0x44bf80.., wait status at most
  0x44e001, the cleanup remainder at 0x44dfc8) lie below it;
* the NSM response starts at 0x44e040, the pipe slots at 0x451080, the bodies at 0x4510c0 and
  above, so all lie above it.
Crypto outputs are in the phase frame below 0x447fd0, at or above 0x4510c0, or in the scalar
CALL's frame.
So a kept row whose bytes lie inside CONFIG has all its `CallMisses` (`configCallMisses`), from
the same operand facts as the slots: `SlotCalls.ioctlRbx_src` (proved) and
`SlotCalls.OutputSpill` (explicit premise).

This module does not import the history induction (moved from `Sub/ExecIsolation/ConfigCalls.lean`,
which keeps `configCallMisses`, the call obligations of the original engine, read through
`Invariant.sourceFacts`). Here the call obligations are `configCallMissesZ`, for the engine copy
`KillSrc/EngineZ.lean`, whose obligations receive the source facts. -/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs X86Proofs CallSetup
open Census Census.Prov Pid1Prov
open Sub.Kept
open Sub.Kept.SlotCalls (IoctlRbx OutputSpill Operands toNat_add_of callerRsp callerRspAt)

/-- The byte set lies inside CONFIG `[0x44e008, 0x44e040)`. -/
def InConfig (Q : Nat → Prop) : Prop := ∀ a, Q a → 0x44e008 ≤ a ∧ a < 0x44e040

variable {Q : Nat → Prop}

theorem not_cfg (sub : InConfig Q) {a : Nat} (apart : a < 0x44e008 ∨ 0x44e040 ≤ a) : ¬ Q a := by
  intro q
  have := sub a q
  omega

/-- A buffer `[a, a + n)` below CONFIG or above it. -/
theorem clear (sub : InConfig Q) {a n : Nat} (apart : a + n ≤ 0x44e008 ∨ 0x44e040 ≤ a) :
    ∀ j < n, ¬ Q (a + j) :=
  fun _ small => not_cfg sub (by omega)

theorem cfg_not_all (sub : InConfig Q) : ¬ ∀ a, Q a := by
  intro all
  exact not_cfg sub (a := 0) (by omega) (all 0)

/-! ## `read` (0) -/

/-- The `read` clause of `CopyBounds` for the save slot. -/
def ReadApart (Q : Nat → Prop) (a : RawArguments) : Prop :=
  a.arg2.toNat + a.arg3.toNat ≤ 2 ^ 64 ∧
    ∀ j < a.arg3.toNat, ¬ Q (a.arg2.toNat + j)

/-- Header and body reads, including short reads and retries: the live `ReadCursor` puts a
header read in `[0x44bfa8, 0x44bfb0)` and a body read at or above `0x4510c0`. -/
theorem read_wire (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce) (caller : wireReadCaller h) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  have past : PriorTransfers h := src.extra.transfers
  have machines : ∀ e ∈ h, MachineInv e.before := src.prefixMachine
  have archive : FrameArchive h := sourceFrameArchive src
  let wrapper := (0x4000ce, Wrappers.pre4000ce)
  obtain ⟨_, ⟨f, head, _, _, _, keep⟩, values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  obtain ⟨_, top, which⟩ := caller
  cases Option.some.inj (top.symm.trans head)
  have main : f.edge.before.RIP.toNat ∈ [0x400ab7, 0x4009e9, 0x400a4b, 0x400b79, 0x400ceb] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ which))
  obtain ⟨g, stack, slot, root, rsp⟩ := mainCallerFrames inv past archive head main
  obtain ⟨pre, _, prior, _, _, sel, _, frames⟩ :=
    (privconst% ProvableZdr.Gate.Census.Prov.CleanupFrames ProvableZdr.Gate.Proof.Census.Prov.beforeCaller)
      inv past archive head
  have present : pre ≠ [] := by intro eq; rw [stack, eq] at frames; cases frames
  have side : ∃ header : Bool,
      f.edge.before.RIP.toNat = if header then ReleasePC.headerRead else ReleasePC.bodyRead := by
    rcases List.mem_cons.mp which with h | b
    · exact ⟨true, h⟩
    · exact ⟨false, List.mem_singleton.mp b⟩
  obtain ⟨header, pos⟩ := side
  have inLoop : f.edge.before.RIP.toNat ∈ (if header then [ReleasePC.headerLoop, ReleasePC.headerRead]
      else [ReleasePC.bodyLoop, ReleasePC.bodyRead]) := by cases header <;> rw [pos] <;> decide
  obtain ⟨part, base, copied, ch, partPC, cur, _, baseAt, _, args⟩ :=
    (prior.endpoint.refined.wire present).readLoop header sel inLoop
  obtain ⟨_, ptr, len⟩ := args (pos.trans partPC.symm)
  have si : s.regValue .rsi = f.edge.before.regValue .rsi := (values .rsi).trans (keep .rsi (by decide))
  have dx : s.regValue .rdx = f.edge.before.regValue .rdx := (values .rdx).trans (keep .rdx (by decide))
  change (s.regValue .rsi).toNat + (s.regValue .rdx).toNat ≤ 2 ^ 64 ∧
    ∀ j < (s.regValue .rdx).toNat, ¬ Q ((s.regValue .rsi).toNat + j)
  rw [si, dx, ptr, len]
  have remaining := cur.remaining
  cases part with
  | header =>
    change base = (f.edge.before.regValue .rsp).toNat + 8 at baseAt
    rw [rsp] at baseAt
    change base = 0x44bfa8 at baseAt
    subst base
    change copied.size < 8 at remaining
    change _ + (8 - copied.size) ≤ 2 ^ 64 ∧ ∀ j < 8 - copied.size, _
    exact ⟨by omega, clear sub (by omega)⟩
  | body t n =>
    change base = 0x4510c0 at baseAt
    subst base
    have limit := (cur.header t n rfl).2
    change copied.size < n at remaining
    change _ + (n - copied.size) ≤ 2 ^ 64 ∧ ∀ j < n - copied.size, _
    exact ⟨by omega, clear sub (by omega)⟩

/-- The four fixed-size reads: the heartbeat byte (`RSP + 7`, `RSP = 0x44bf80`), the marker EOF
byte (`RSP + 8`, `RSP = 0x44bfa0`), the child-status byte and the 1 KiB discard array
(`RSP + 0x1e0`, `RSP = 0x4479d0`). -/
theorem read_fixed (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧
      f.edge.before.RIP.toNat ∈ [0x4005ab, 0x400a4b, 0x4038d7, 0x403954]) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, _, ptr, len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g, other, which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_, _, prior, before, sel⟩ := atTopCaller inv src head
  have vis := Control.activeContext sel.1 sel.2
  rcases List.mem_cons.mp which with heartbeat | others
  · have buf := heartbeatLocal prior before vis
      (by change f.edge.before.RIP.toNat ∈ _; rw [heartbeat]; decide)
    change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 7 at buf
    have sp := callerRspAt inv src head heartbeat (lo := 0x44bf80) (by decide)
    rw [heartbeat] at ptr len
    change _ = f.edge.before.regValue .r14 at ptr
    change _ = 1 at len
    unfold ReadApart
    rw [ptr, len, buf, sp]
    exact ⟨by decide, clear sub (by decide)⟩
  rcases List.mem_cons.mp others with eof | phase
  · have buf := markerEofLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [eof]; decide)
    change f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 8 at buf
    have sp := callerRspAt inv src head eof (lo := 0x44bfa0) (by decide)
    rw [eof] at ptr len
    change _ = f.edge.before.regValue .rbx at ptr
    change _ = 1 at len
    unfold ReadApart
    rw [ptr, len, buf, sp]
    exact ⟨by decide, clear sub (by decide)⟩
  · have sites : ∀ n ∈ [0x4038d7, 0x403954], Sub.Pid1Stack.rspIn n = (0x4479d0, 0x4479d0) ∧
        readBufferReg n = .r13 := by decide +kernel
    obtain ⟨point, reg⟩ := sites _ phase
    have sp := callerRspAt inv src head rfl point
    have bounds : f.edge.before.regValue .r13 = f.edge.before.regValue .rsp + 0x1e0 ∧
        (Engine.syscallArguments (ThreadContext.capture s)).arg3.toNat ≤ 1024 := by
      rcases List.mem_cons.mp phase with status | discard
      · exact ⟨statusLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [status]; decide),
          by rw [len, status]; change 1 ≤ 1024; decide⟩
      · have here := List.mem_singleton.mp discard
        exact ⟨discardLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [here]; decide),
          by rw [len, here]; change 1024 ≤ 1024; decide⟩
    unfold ReadApart
    rw [ptr, reg, bounds.1, sp]
    change 0x447bb0 + _ ≤ 2 ^ 64 ∧ ∀ j < _, ¬ Q (0x447bb0 + j)
    have bound := bounds.2
    exact ⟨by omega, clear sub (by omega)⟩

/-- Each partial marker read writes a suffix of the sixteen bytes `[RSP + 16, RSP + 32)`. -/
theorem read_marker (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x4009e9) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, _, ptr, len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g, other, which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_, _, prior, before, sel⟩ := atTopCaller inv src head
  obtain ⟨limit, endOfBuffer⟩ := markerReadExtent prior before (Control.activeContext sel.1 sel.2) which
  have sp := callerRspAt inv src head which (lo := 0x44bfa0) (by decide)
  rw [which] at ptr len
  change _ = f.edge.before.regValue .r15 at ptr
  change _ = f.edge.before.regValue .rbx at len
  change (f.edge.before.regValue .rbx).toNat ≤ 16 at limit
  change f.edge.before.regValue .r15 + f.edge.before.regValue .rbx =
    f.edge.before.regValue .rsp + 32 at endOfBuffer
  rw [sp] at endOfBuffer
  have shifted := congrArg (fun word => word - f.edge.before.regValue .rbx) endOfBuffer
  simp only [BitVec.add_sub_cancel] at shifted
  have p := congrArg BitVec.toNat shifted
  change (f.edge.before.regValue .r15).toNat =
    ((0x44bfc0 : BitVec 64) - f.edge.before.regValue .rbx).toNat at p
  rw [BitVec.toNat_sub_of_le (by change (f.edge.before.regValue .rbx).toNat ≤ 0x44bfc0; omega)] at p
  change _ = 0x44bfc0 - _ at p
  unfold ReadApart
  rw [ptr, len]
  exact ⟨by omega, clear sub (by omega)⟩

/-- The output read fills the discard array or a part of the record buffer above
`0x5510fa` (`OutputExtent`). -/
theorem read_output (sub : InConfig Q) {h s w} (spill : OutputSpill) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x405781) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, _, ptr, len⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  obtain ⟨g, other, which⟩ := caller
  cases Option.some.inj (other.symm.trans head)
  obtain ⟨_, _, prior, before, sel⟩ := atTopCaller inv src head
  have bounds := outputReadExtent_of_spill spill prior before (Control.activeContext sel.1 sel.2) which
  rw [which] at ptr len
  change _ = f.edge.before.regValue .rbp at ptr
  change _ = f.edge.before.regValue .r13 at len
  change OutputExtent (f.edge.before.regValue .rbp) (f.edge.before.regValue .r13) at bounds
  unfold ReadApart
  rw [ptr, len]
  rcases bounds with ⟨p, n⟩ | ⟨lo, hi⟩
  · rw [p, n]
    exact ⟨by decide, clear sub (by decide)⟩
  · exact ⟨by omega, clear sub (by omega)⟩

/-- All eight callers of the read wrapper. -/
theorem read_apart (sub : InConfig Q) {h s w} (spill : OutputSpill) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce) :
    ReadApart Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, calls, _, _⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  have callers : ∀ n ∈ gateDirectSources 0x4000c0,
      n ∈ [ReleasePC.headerRead, ReleasePC.bodyRead] ∨ n ∈ [0x4005ab, 0x400a4b, 0x4038d7, 0x403954] ∨
      n = 0x4009e9 ∨ n = 0x405781 := by decide +kernel
  rcases callers _ calls with wire | fixedSize | marker | output
  · exact read_wire sub inv src on pc ⟨f, head, wire⟩
  · exact read_fixed sub inv src on pc ⟨f, head, fixedSize⟩
  · exact read_marker sub inv src on pc ⟨f, head, marker⟩
  · exact read_output sub spill inv src on pc ⟨f, head, output⟩

/-! ## The other writing wrappers -/

/-- NSM `ioctl` (16): the 32-byte request at `0x447a50` and the response buffer
`[0x44e040, 0x44e040 + 0x3000)`. -/
theorem ioctl_apart (sub : InConfig Q) {h s w} (rbx : IoctlRbx) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000f6) :
    PrefixTransfers.NsmWriteDisjoint Q s.external
      (Engine.syscallArguments (ThreadContext.capture s)).arg3 := by
  let b := (0x4000f6, Wrappers.pre4000f6)
  obtain ⟨start, ⟨f, top, _, source, _, kept⟩, values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.extra.transfers src.prefixMachine on
      (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x402efc] := by decide +kernel
  have loc : f.edge.before.RIP = 0x402efc :=
    BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_, _, prior, earlier, _, sel⟩ :=
    callerArchive inv src.extra.transfers src.prefixMachine (List.mem_of_head? top)
  have addr : s.regValue .rdx = 0x447a50 :=
    (values .rdx).trans ((kept .rsi (by decide)).trans
      ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.IssueAttest ProvableZdr.Gate.Proof.Pid1Prov.ioctlCallerArg)
        prior earlier sel loc))
  change PrefixTransfers.NsmWriteDisjoint _ s.external (s.regValue .rdx)
  rw [addr]
  constructor
  · intro j small
    exact ⟨⟨by change 0x408000 ≤ 0x447a50 + j; omega, by change 0x447a50 + j - 0x408000 < 0x14c728; omega⟩,
      not_cfg sub (by change 0x447a50 + j < 0x44e008 ∨ _; omega)⟩
  · intro sp space raw j small
    have decoded : littleEndianAt raw 16 8 = 0x44e040 :=
      responseOperand_of_rbx inv src.extra.transfers src.prefixMachine on pc (rbx inv src on pc) space
    have cap : j < 0x3000 := Nat.lt_of_lt_of_le small (Nat.min_le_left _ _)
    rw [decoded]
    exact not_cfg sub (by change _ ∨ 0x44e040 ≤ 0x44e040 + j; omega)

/-- `wait4` (61): the status word of each of the four callers is `RSP + waitOffset` in a stack
frame below the slot. -/
theorem wait_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    ∀ j < 4, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat + j) := by
  obtain ⟨f, top, call, addr⟩ := waitStatus_of_table inv src.extra.transfers src.prefixMachine on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260, (Sub.Pid1Stack.rspIn p).1 = (Sub.Pid1Stack.rspIn p).2 ∧
      (Sub.Pid1Stack.rspIn p).1 + waitOffset p + 4 ≤ 0x44e001 := by decide +kernel
  obtain ⟨point, fit⟩ := sites _ call
  have r := callerRsp inv src top
  rw [addr, toNat_add_of rfl (by omega)]
  exact clear sub (by omega)

/-- `clock_gettime` (228): sixteen bytes at `phaseSP + 0x1e0`. -/
theorem clock_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400328) :
    ∀ j < 16, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat + j) := by
  obtain ⟨addr, _⟩ := clockBuffer_of_table inv src.extra.transfers src.prefixMachine on pc
  rw [addr]
  exact clear sub (by decide)

/-- `clock_nanosleep` (230): only the relative cleanup sleep (`0x400951`) saves a remainder,
sixteen bytes at `RSP + 0x18 = 0x44dfc8`. -/
theorem sleep_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400349) :
    sleepRemainderDisjoint Q
      (Engine.syscallArguments (ThreadContext.capture s)) := by
  apply sleepRemainder_of_table inv src.extra.transfers src.prefixMachine on pc
  intro f head caller
  obtain ⟨_, _, prior, before, sel⟩ := atTopCaller inv src head
  have localReg := sleepLocal prior before (Control.activeContext sel.1 sel.2)
    (by change f.edge.before.RIP.toNat ∈ _; rw [caller]; decide)
  change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 0x18 at localReg
  have sp := callerRspAt inv src head (pc := 0x400951) (by rw [caller]; rfl) (lo := 0x44dfb0) (by decide)
  rw [localReg, sp]
  exact clear sub (by decide)

/-- `pipe2` (293): eight bytes at `0x451080`, `0x451088` or `0x451090`, ending at the slot. -/
theorem pipe_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400115) :
    ∀ j < 8, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg1.toNat + j) := by
  obtain ⟨_, _, _, which, _, _, args, _, _⟩ :=
    pipeSetup_at_issue inv src.extra.transfers src.prefixMachine on pc (prepInv_of_source inv src)
  change ∀ j < 8, ¬ Q ((s.regValue .rdi).toNat + j)
  rw [args.rdi]
  cases which <;> exact clear sub (by decide)

/-- `getrandom` (318): thirty-two bytes at `0x4479f0`, from the table row at the draw CALL
(`0x401453`), carried in the caller's `Pid1Frames`. -/
theorem random_apart (sub : InConfig Q) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400155) :
    ∀ j < 32, ¬ Q
      ((Engine.syscallArguments (ThreadContext.capture s)).arg1.toNat + j) := by
  let b := (0x400155, Wrappers.pre400155)
  obtain ⟨_, ⟨f, top, _, source, _, kept⟩, values⟩ :=
    callerAtIssue (b := b) (by decide +kernel) (by decide) inv src.extra.transfers src.prefixMachine on
      (by rw [pc]; rfl)
  have only : gateDirectSources (wrapperEntryPC b).toNat = [0x401453] := by decide +kernel
  have loc : f.edge.before.RIP = 0x401453 :=
    BitVec.toNat_inj.mp (List.mem_singleton.mp (only ▸ source))
  obtain ⟨_, _, _, before, sel⟩ := atTopCaller inv src top
  have row : (gateTable (ThreadContext.capture f.edge.before).RIP.toNat).isSome := by
    change (gateTable f.edge.before.RIP.toNat).isSome
    rw [loc]
    decide +kernel
  have buf := drawArgument_of_table (before.extra.pid1Frames.2.2.2.2.1 sel row) loc
  have arg : s.regValue .rdi = 0x4479f0 := (values .rdi).trans ((kept .rdi (by decide)).trans buf)
  change ∀ j < 32, ¬ Q ((s.regValue .rdi).toNat + j)
  rw [arg]
  exact clear sub (by decide)

/-! ## The issue -/

/-- The seven parent wrappers that issue a writing syscall. -/
private theorem writingSites : ∀ r ∈ Coverage.syscallRows,
    (r.2 = 0 → r.1 = 0x4000ce) ∧ (r.2 = 16 → r.1 = 0x4000f6) ∧ (r.2 = 61 → r.1 = 0x400270) ∧
    (r.2 = 228 → r.1 = 0x400328) ∧ (r.2 = 230 → r.1 = 0x400349) ∧ (r.2 = 293 → r.1 = 0x400115) ∧
    (r.2 = 318 → r.1 = 0x400155) := by decide +kernel

private theorem syscallRows_reached : ∀ p ∈ syscallPCs.map BitVec.toNat, ReleasePC.reached p = true := by
  decide +kernel

/-- The table row at a PID-1 `SYSCALL`, from the PID-1 table carried in `Pid1Frames`. -/
theorem issueFacts {h s} (src : SourceFacts h s) (on : Control.selected s) (site : s.RIP ∈ syscallPCs) :
    HoldsAt gateTable h s (ThreadContext.capture s) := by
  apply src.extra.pid1Frames.2.2.2.2.1 on
  change (gateTable s.RIP.toNat).isSome
  simp [gateTable, syscallRows_reached _ (List.mem_map_of_mem site)]

/-- The copy bounds of every PID-1 issue for a byte set inside CONFIG. -/
theorem cfgCopies (sub : InConfig Q) {h s w} (ops : Operands) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) :
    CopyBounds Q s.external
      (Engine.syscallNumber (ThreadContext.capture s)).toNat
      (Engine.syscallArguments (ThreadContext.capture s)) := by
  have row := (syscall_registers_of_table (issueFacts src on site) site).1.row
  obtain ⟨r0, r16, r61, r228, r230, r293, r318⟩ := writingSites _ row
  constructor
  · intro n; exact read_apart sub ops.spill inv src on (BitVec.toNat_inj.mp (r0 n))
  · intro n; exact ioctl_apart sub ops.rbx inv src on (BitVec.toNat_inj.mp (r16 n))
  · intro n; exact .inr (wait_apart sub inv src on (BitVec.toNat_inj.mp (r61 n)))
  · intro n; exact clock_apart sub inv src on (BitVec.toNat_inj.mp (r228 n))
  · intro n; exact sleep_apart sub inv src on (BitVec.toNat_inj.mp (r230 n))
  · intro n; exact pipe_apart sub inv src on (BitVec.toNat_inj.mp (r293 n))
  · intro n; exact random_apart sub inv src on (BitVec.toNat_inj.mp (r318 n))

/-- At every PID-1 `SYSCALL`, the saved entry's copy-out misses the byte set inside CONFIG. -/
theorem cfgBounds_at_issue (sub : InConfig Q) {h s w i u es} (ops : Operands) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds Q u entry := by
  obtain ⟨t, e, found, pending, result, _⟩ := issueWriteBounds_of_table inv on site (issueFacts src on site)
    (cfg_not_all sub) (CopyBounds.of_issue inv on site step (cfgCopies sub ops inv src on site)) step
  exact ⟨t, e, found, pending, result⟩

private theorem gateInstruction_in_gate {h s} (m : Control.MachineControl h s)
    (active : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    Control.GateInstruction s :=
  (privconst% ProvableZdr.Gate.Census.StackAligned ProvableZdr.Gate.Proof.Census.gateInstruction_of_in_gate)
    m active lo hi

set_option maxHeartbeats 1600000 in
/-- The crypto outputs miss a byte set inside CONFIG, from the output pointer and length registers at the
crypto CALLs (`Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters`) and the scalar CALL's frame. -/
theorem cfgCrypto_of (sub : InConfig Q) (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegisters) :
    ∀ {h w im e ret}, Invariant installed h e.before w → Parts h e.before →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
      ∀ a, Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro h w im e ret inv parts past call a addr out
  replace addr := sub _ addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp Sub.Kept.crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  by_cases scalar : s.RIP = 0x401547
  · have p1 : s.RIP.toNat = 0x401547 := by rw [scalar]; rfl
    have t1 : u.RIP.toNat = 0x1019f0 := by rw [p1] at mem; omega
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call scalar
    change reg u .rcx ≤ a ∧ a < reg u .rcx + reg u .r8 at out
    rw [frame.output, frame.capacity] at out
    omega
  · have gate := gateInstruction_in_gate inv.endpoint.refined.machine active bounds.1 bounds.2
    have R := regs inv parts.machine parts.stack parts.liveFrames parts.frames
      (fun sp => (past sp).frames) active gate scalar step im ret call
    unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
    dsimp only at R
    rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
    all_goals
      rw [p1] at R
      rw [t1] at img
      simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
      subst img
    all_goals first
      | exact absurd (BitVec.toNat_inj.mp (by rw [p1]; rfl)) scalar
      | skip
    all_goals
      obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
      simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
      simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at out
      try simp at out
      first
        | (have hl' := hl _ rfl; omega)
        | omega


set_option maxHeartbeats 1600000 in
/-- `cfgCrypto_of` at a state with source facts, from `CryptoOutputRegistersSrc`. -/
theorem cfgCrypto_src (sub : InConfig Q) (regs : Sub.Pid1Stack.ClaimsJCopy.CryptoOutputRegistersSrc) :
    ∀ {h w im e ret}, Invariant installed h e.before w → SourceFacts h e.before → Parts h e.before →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → CryptoCall im e ret →
      ∀ a, Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  intro h w im e ret inv src parts past call a addr out
  replace addr := sub _ addr
  obtain ⟨s, d, u, es⟩ := e
  obtain ⟨i, dec, ordinary⟩ := call.run
  dsimp only at dec ordinary
  subst dec
  have ev : es = [] := call.events
  subst ev
  have step : Engine.step P s (.run i) = .next u [] := ordinary.step
  have active : Control.selected s := cryptoCall_selected call
  have push := CallSetup.call_push inv.endpoint.refined.machine call
  have pR : ∀ g : X86.Syntax.Reg, g ≠ .rsp → (u.regValue g).toNat = (s.regValue g).toNat :=
    fun g hg => push.registers g hg
  have img := Sub.Pid1Stack.ClaimsJCopy.image_of_call call
  have mem := call.call
  dsimp only at mem img out
  have bounds := List.all_eq_true.mp Sub.Kept.crypto_sites_gate _ mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
  simp only [ReleasePC.cryptoCalls, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  by_cases scalar : s.RIP = 0x401547
  · have p1 : s.RIP.toNat = 0x401547 := by rw [scalar]; rfl
    have t1 : u.RIP.toNat = 0x1019f0 := by rw [p1] at mem; omega
    rw [t1] at img
    simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
    subst img
    have frame := CallSetup.scalar_frame inv.endpoint.refined.machine call scalar
    change reg u .rcx ≤ a ∧ a < reg u .rcx + reg u .r8 at out
    rw [frame.output, frame.capacity] at out
    omega
  · have gate := gateInstruction_in_gate inv.endpoint.refined.machine active bounds.1 bounds.2
    have R := regs inv src parts.machine parts.stack parts.liveFrames parts.frames
      (fun sp => (past sp).frames) active gate scalar step im ret call
    unfold Sub.Pid1Stack.ClaimsJCopy.RegsAt at R
    dsimp only at R
    rcases mem with ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ |
      ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩ | ⟨p1, t1, -⟩
    all_goals
      rw [p1] at R
      rw [t1] at img
      simp only [Sub.Pid1Stack.ClaimsJCopy.imageOf, Option.some.injEq] at img
      subst img
    all_goals first
      | exact absurd (BitVec.toNat_inj.mp (by rw [p1]; rfl)) scalar
      | skip
    all_goals
      obtain ⟨hp, hl⟩ := R _ _ _ _ rfl
      simp only [CryptoImage.output, CryptoBridge.inRange, t1] at out
      simp only [pR .rcx (by decide), pR .r8 (by decide), pR .r9 (by decide)] at out
      try simp at out
      first
        | (have hl' := hl _ rfl; omega)
        | omega


/-- The copy bounds at every PID-1 `SYSCALL` for a byte set inside CONFIG. -/
theorem issueBounds (sub : InConfig Q) (spill : OutputSpill) : CallsCarrier.IssueBounds Q :=
  fun inv src on site step => cfgBounds_at_issue sub ⟨SlotCalls.ioctlRbx_src, spill⟩ inv src on site step

/-- Every call of a kept row whose bytes lie inside CONFIG misses them, as call obligations that
receive the source facts (`KillSrc.CallMissesZ`). -/
theorem configCallMissesZ (spill : OutputSpill) {r : Row} (sub : InConfig r.Q) :
    ∀ p ∈ r.live, KillSrc.CallMissesZ (fun h s => SourceFacts h s) r p := fun _ _ =>
  { pending := fun inv src _ _ call _ =>
      CallsCarrier.pendingCall_q (issueBounds sub spill) inv src call
    blocked := fun inv src _ _ _ _ _ found phase _ =>
      CallsCarrier.blocked_q (issueBounds sub spill) inv src found phase
    crypto := fun inv src parts past call _ a q =>
      cfgCrypto_src sub Sub.Pid1Stack.cryptoOutputRegistersSrc inv src parts past call a q }

end ProvableZdr.Gate.Proof.Sub.ExecIsolation.ConfigCalls
