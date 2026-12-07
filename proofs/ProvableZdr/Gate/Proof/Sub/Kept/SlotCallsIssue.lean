import ProvableZdr.Gate.Proof.Pid1Prov.IssueAll
import ProvableZdr.Gate.Proof.Pid1Prov.ResponseWord
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspAt

/-! # The child slot misses PID 1's copy-out at issue

At every PID-1 `SYSCALL`, the saved entry's write bounds (`Extra.CallWriteBounds`) hold for
`Sub.MTruncate.ChildSlotAddress`: `ACTIVE` (`0x44e001`) and the child slot
(`[0x451098, 0x4510a0)`). The proof is the issue proof for the stack set
(`Pid1Prov.pid1WriteBounds_of_operands`) with only the last step changed: each buffer is placed
by its address, not by the live frames.

* Writing syscalls are issued only at the seven parent wrappers (`writingSites`). The row at the
  issue comes from the PID-1 table carried in `Pid1Frames` (`issueFacts`), so there is no
  separate case for the child-only wrappers.
* A stack buffer is `RSP + c` in the calling frame, and `Sub.Pid1Stack.rspIn` gives that frame's
  `RSP` exactly (`callerRsp`). Every gate stack lies below `0x44e001`.
* The body read fills `[0x4510c0, 0x5510d0)` and the output read the discard array or
  `[0x5510fa, 0x554712)` (`OutputExtent`), all above the slot. The pipe arrays
  `[0x451080, 0x451098)` end at the slot, and the NSM response buffer is
  `[0x44e040, 0x451040)`.

Two operand facts are not provable on this base and are explicit premises (`Operands`):
* `IoctlRbx`: RBX is the session base `0x44e040` at the NSM ioctl `SYSCALL` (`0x4000f6`), so the
  response pointer in the request header is `0x44e040` (`Pid1Prov.responseOperand_of_rbx`). It is
  `rbx_at_ioctl_of_table`, which needs that
  commit's session-ingress row at `0x402ed8`.
* `OutputSpill`: the output read's record-pointer spill word `0x447b98` holds `0x5510f1` at
  `0x405753`. It is exactly the `spill` premise of `Pid1Prov.outputReadExtent_of_spill` and
  `pid1WriteBounds_of_operands`; that commit adds the R15/spill rows that supply it.
The draw table premise of `pid1WriteBounds_of_operands` is discharged here from `Pid1Frames`. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls CallSetup Census Census.Prov
open Pid1Prov X86Proofs

/-! ## Premises and address arithmetic -/

/-- RBX at the NSM ioctl `SYSCALL` is the session base. -/
def IoctlRbx : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x4000f6 → s.regValue .rbx = 0x44e040

/-- The output read's record-pointer spill word at `0x405753` (the `spill` premise of
`Pid1Prov.outputReadExtent_of_spill`). -/
def OutputSpill : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x405753 → memLoad s.external 0x447b98 64 = 0x5510f1

/-- The two operand facts this base does not prove. -/
structure Operands : Prop where
  rbx : IoctlRbx
  spill : OutputSpill

theorem not_slot {a : Nat} (apart : a < 0x44e001 ∨ (0x44e001 < a ∧ a < 0x451098) ∨ 0x4510a0 ≤ a) :
    ¬ Sub.MTruncate.ChildSlotAddress a := by
  intro slot
  rcases slot with rfl | ⟨lo, hi⟩ <;> omega

/-- A buffer `[a, a + n)` below `ACTIVE`, strictly between `ACTIVE` and the slot, or above it. -/
theorem clear {a n : Nat}
    (apart : a + n ≤ 0x44e001 ∨ (0x44e001 < a ∧ a + n ≤ 0x451098) ∨ 0x4510a0 ≤ a) :
    ∀ j < n, ¬ Sub.MTruncate.ChildSlotAddress (a + j) :=
  fun _ small => not_slot (by omega)

theorem slot_not_all : ¬ ∀ a, Sub.MTruncate.ChildSlotAddress a := by
  intro all
  exact not_slot (a := 0) (by omega) (all 0)

theorem toNat_add_of {x : BitVec 64} {a c : Nat} (base : x.toNat = a) (fit : a + c < 2 ^ 64) :
    (x + BitVec.ofNat 64 c).toNat = a + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, base, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt fit]

/-! ## The calling frame -/

/-- The caller of the live wrapper: its archived invariant and source facts, and its `RSP`
in the interval `rspIn` of its CALL. -/
theorem callerRsp {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) :
    (Sub.Pid1Stack.rspIn f.edge.before.RIP.toNat).1 ≤ (f.edge.before.regValue .rsp).toNat ∧
      (f.edge.before.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn f.edge.before.RIP.toNat).2 := by
  obtain ⟨_, _, _, before, sel⟩ := atTopCaller inv src head
  exact Sub.Pid1Stack.rsp_in_of_selected before.extra.pid1Frames.2.1 sel

/-- The caller's `RSP` at a CALL whose interval is a single point. -/
theorem callerRspAt {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) {pc lo : Nat} (loc : f.edge.before.RIP.toNat = pc)
    (point : Sub.Pid1Stack.rspIn pc = (lo, lo)) : f.edge.before.regValue .rsp = BitVec.ofNat 64 lo := by
  have r := callerRsp inv src head
  rw [loc, point] at r
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (f.edge.before.regValue .rsp).isLt; omega)]
  omega

/-! ## `read` (0) -/

/-- The `read` clause of `CopyBounds` for the slot. -/
def ReadApart (a : RawArguments) : Prop :=
  a.arg2.toNat + a.arg3.toNat ≤ 2 ^ 64 ∧
    ∀ j < a.arg3.toNat, ¬ Sub.MTruncate.ChildSlotAddress (a.arg2.toNat + j)

/-- Header and body reads, including short reads and retries: the live `ReadCursor` puts a
header read in `[0x44bfa8, 0x44bfb0)` and a body read at or above `0x4510c0`. -/
theorem read_wire {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce) (caller : wireReadCaller h) :
    ReadApart (Engine.syscallArguments (ThreadContext.capture s)) := by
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
    ∀ j < (s.regValue .rdx).toNat, ¬ Sub.MTruncate.ChildSlotAddress ((s.regValue .rsi).toNat + j)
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
    exact ⟨by omega, clear (.inl (by omega))⟩
  | body t n =>
    change base = 0x4510c0 at baseAt
    subst base
    have limit := (cur.header t n rfl).2
    change copied.size < n at remaining
    change _ + (n - copied.size) ≤ 2 ^ 64 ∧ ∀ j < n - copied.size, _
    exact ⟨by omega, clear (.inr (.inr (by omega)))⟩

/-- The four fixed-size reads: the heartbeat byte (`RSP + 7`, `RSP = 0x44bf80`), the marker EOF
byte (`RSP + 8`, `RSP = 0x44bfa0`), the child-status byte and the 1 KiB discard array
(`RSP + 0x1e0`, `RSP = 0x4479d0`). -/
theorem read_fixed {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧
      f.edge.before.RIP.toNat ∈ [0x4005ab, 0x400a4b, 0x4038d7, 0x403954]) :
    ReadApart (Engine.syscallArguments (ThreadContext.capture s)) := by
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
    exact ⟨by decide, clear (.inl (by decide))⟩
  rcases List.mem_cons.mp others with eof | phase
  · have buf := markerEofLocal prior before vis (by change f.edge.before.RIP.toNat ∈ _; rw [eof]; decide)
    change f.edge.before.regValue .rbx = f.edge.before.regValue .rsp + 8 at buf
    have sp := callerRspAt inv src head eof (lo := 0x44bfa0) (by decide)
    rw [eof] at ptr len
    change _ = f.edge.before.regValue .rbx at ptr
    change _ = 1 at len
    unfold ReadApart
    rw [ptr, len, buf, sp]
    exact ⟨by decide, clear (.inl (by decide))⟩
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
    change 0x447bb0 + _ ≤ 2 ^ 64 ∧ ∀ j < _, ¬ Sub.MTruncate.ChildSlotAddress (0x447bb0 + j)
    have bound := bounds.2
    exact ⟨by omega, clear (.inl (by omega))⟩

/-- Each partial marker read writes a suffix of the sixteen bytes `[RSP + 16, RSP + 32)`. -/
theorem read_marker {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x4009e9) :
    ReadApart (Engine.syscallArguments (ThreadContext.capture s)) := by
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
  exact ⟨by omega, clear (.inl (by omega))⟩

/-- The output read fills the discard array or a part of the record buffer above
`0x5510fa` (`OutputExtent`). -/
theorem read_output {h s w} (spill : OutputSpill) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce)
    (caller : ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat = 0x405781) :
    ReadApart (Engine.syscallArguments (ThreadContext.capture s)) := by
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
    exact ⟨by decide, clear (.inl (by decide))⟩
  · exact ⟨by omega, clear (.inr (.inr (by omega)))⟩

/-- All eight callers of the read wrapper. -/
theorem read_apart {h s w} (spill : OutputSpill) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000ce) :
    ReadApart (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f, head, calls, _, _⟩ := readArguments_at_issue inv src.extra.transfers src.prefixMachine on pc
  have callers : ∀ n ∈ gateDirectSources 0x4000c0,
      n ∈ [ReleasePC.headerRead, ReleasePC.bodyRead] ∨ n ∈ [0x4005ab, 0x400a4b, 0x4038d7, 0x403954] ∨
      n = 0x4009e9 ∨ n = 0x405781 := by decide +kernel
  rcases callers _ calls with wire | fixedSize | marker | output
  · exact read_wire inv src on pc ⟨f, head, wire⟩
  · exact read_fixed inv src on pc ⟨f, head, fixedSize⟩
  · exact read_marker inv src on pc ⟨f, head, marker⟩
  · exact read_output spill inv src on pc ⟨f, head, output⟩

/-! ## The other writing wrappers -/

/-- NSM `ioctl` (16): the 32-byte request at `0x447a50` and the response buffer
`[0x44e040, 0x44e040 + 0x3000)`. -/
theorem ioctl_apart {h s w} (rbx : IoctlRbx) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4000f6) :
    PrefixTransfers.NsmWriteDisjoint Sub.MTruncate.ChildSlotAddress s.external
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
      not_slot (by change 0x447a50 + j < 0x44e001 ∨ _; omega)⟩
  · intro sp space raw j small
    have decoded : littleEndianAt raw 16 8 = 0x44e040 :=
      responseOperand_of_rbx inv src.extra.transfers src.prefixMachine on pc (rbx inv src on pc) space
    have cap : j < 0x3000 := Nat.lt_of_lt_of_le small (Nat.min_le_left _ _)
    rw [decoded]
    exact not_slot (by change _ ∨ (0x44e001 < 0x44e040 + j ∧ 0x44e040 + j < 0x451098) ∨ _; omega)

/-- `wait4` (61): the status word of each of the four callers is `RSP + waitOffset` in a stack
frame below the slot. -/
theorem wait_apart {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    ∀ j < 4, ¬ Sub.MTruncate.ChildSlotAddress
      ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat + j) := by
  obtain ⟨f, top, call, addr⟩ := waitStatus_of_table inv src.extra.transfers src.prefixMachine on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260, (Sub.Pid1Stack.rspIn p).1 = (Sub.Pid1Stack.rspIn p).2 ∧
      (Sub.Pid1Stack.rspIn p).1 + waitOffset p + 4 ≤ 0x44e001 := by decide +kernel
  obtain ⟨point, below⟩ := sites _ call
  have r := callerRsp inv src top
  rw [addr, toNat_add_of rfl (by omega)]
  exact clear (.inl (by omega))

/-- `clock_gettime` (228): sixteen bytes at `phaseSP + 0x1e0`. -/
theorem clock_apart {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400328) :
    ∀ j < 16, ¬ Sub.MTruncate.ChildSlotAddress
      ((Engine.syscallArguments (ThreadContext.capture s)).arg2.toNat + j) := by
  obtain ⟨addr, _⟩ := clockBuffer_of_table inv src.extra.transfers src.prefixMachine on pc
  rw [addr]
  exact clear (.inl (by decide))

/-- `clock_nanosleep` (230): only the relative cleanup sleep (`0x400951`) saves a remainder,
sixteen bytes at `RSP + 0x18 = 0x44dfc8`. -/
theorem sleep_apart {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400349) :
    sleepRemainderDisjoint Sub.MTruncate.ChildSlotAddress
      (Engine.syscallArguments (ThreadContext.capture s)) := by
  apply sleepRemainder_of_table inv src.extra.transfers src.prefixMachine on pc
  intro f head caller
  obtain ⟨_, _, prior, before, sel⟩ := atTopCaller inv src head
  have localReg := sleepLocal prior before (Control.activeContext sel.1 sel.2)
    (by change f.edge.before.RIP.toNat ∈ _; rw [caller]; decide)
  change f.edge.before.regValue .r14 = f.edge.before.regValue .rsp + 0x18 at localReg
  have sp := callerRspAt inv src head (pc := 0x400951) (by rw [caller]; rfl) (lo := 0x44dfb0) (by decide)
  rw [localReg, sp]
  exact clear (.inl (by decide))

/-- `pipe2` (293): eight bytes at `0x451080`, `0x451088` or `0x451090`, ending at the slot. -/
theorem pipe_apart {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400115) :
    ∀ j < 8, ¬ Sub.MTruncate.ChildSlotAddress
      ((Engine.syscallArguments (ThreadContext.capture s)).arg1.toNat + j) := by
  obtain ⟨_, _, _, which, _, _, args, _, _⟩ :=
    pipeSetup_at_issue inv src.extra.transfers src.prefixMachine on pc (prepInv_of_source inv src)
  change ∀ j < 8, ¬ Sub.MTruncate.ChildSlotAddress ((s.regValue .rdi).toNat + j)
  rw [args.rdi]
  cases which <;> exact clear (.inr (.inl (by decide)))

/-- `getrandom` (318): thirty-two bytes at `0x4479f0`, from the table row at the draw CALL
(`0x401453`), carried in the caller's `Pid1Frames`. -/
theorem random_apart {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400155) :
    ∀ j < 32, ¬ Sub.MTruncate.ChildSlotAddress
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
  change ∀ j < 32, ¬ Sub.MTruncate.ChildSlotAddress ((s.regValue .rdi).toNat + j)
  rw [arg]
  exact clear (.inl (by decide))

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

/-- The copy bounds of every PID-1 issue for the slot. -/
theorem slotCopies {h s w} (ops : Operands) (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) :
    CopyBounds Sub.MTruncate.ChildSlotAddress s.external
      (Engine.syscallNumber (ThreadContext.capture s)).toNat
      (Engine.syscallArguments (ThreadContext.capture s)) := by
  have row := (syscall_registers_of_table (issueFacts src on site) site).1.row
  obtain ⟨r0, r16, r61, r228, r230, r293, r318⟩ := writingSites _ row
  constructor
  · intro n; exact read_apart ops.spill inv src on (BitVec.toNat_inj.mp (r0 n))
  · intro n; exact ioctl_apart ops.rbx inv src on (BitVec.toNat_inj.mp (r16 n))
  · intro n; exact .inr (wait_apart inv src on (BitVec.toNat_inj.mp (r61 n)))
  · intro n; exact clock_apart inv src on (BitVec.toNat_inj.mp (r228 n))
  · intro n; exact sleep_apart inv src on (BitVec.toNat_inj.mp (r230 n))
  · intro n; exact pipe_apart inv src on (BitVec.toNat_inj.mp (r293 n))
  · intro n; exact random_apart inv src on (BitVec.toNat_inj.mp (r318 n))

/-- At every PID-1 `SYSCALL`, the saved entry's copy-out misses the slot. -/
theorem slotBounds_at_issue {h s w i u es} (ops : Operands) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds Sub.MTruncate.ChildSlotAddress u entry := by
  obtain ⟨t, e, found, pending, result, _⟩ := issueWriteBounds_of_table inv on site (issueFacts src on site)
    slot_not_all (CopyBounds.of_issue inv on site step (slotCopies ops inv src on site)) step
  exact ⟨t, e, found, pending, result⟩

end ProvableZdr.Gate.Proof.Sub.Kept.SlotCalls
