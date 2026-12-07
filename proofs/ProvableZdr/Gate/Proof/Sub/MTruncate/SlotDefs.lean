import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Contracts.Coverage.PhaseKept

/-! Child-slot invariant at `gate_cleanup`: definitions and routed premises.

`ACTIVE` is the byte at `0x44e001`; the child slot is the word at `0x451098`
(`SESSION + 0x3058`). A child `tid` is *live* while it is outstanding and no PID-1 `wait4` on
it has failed. While a child is live, PID 1 is in one of four positions: normal (ACTIVE = 1 and
slot = tid), the fork window (`0x400216`, `0x4037aa`..`0x4037bc`), one of the four lanes
between its slot clear and its `wait4` completion, or the terminal `gate_stop` tail. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser

/-- The eight gate instructions that store into `ACTIVE` or the child slot:
* `0x4000a7`: terminal `gate_stop` BSS scrub (`rep stosb`);
* `0x40042e`, `0x400628`, `0x403874`, `0x4039a1`: the four lane clears
  (`Request::cleanup`, `gate_cleanup`, collect, failure);
* `0x400b4b`, `0x400b56`: `gate_main` boot initialisation (slot := 0, ACTIVE := 1);
* `0x4037bc`: the post-fork parent store (slot := fork result). -/
def childSlotWriterPCs : List (BitVec 64) :=
  [0x4000a7, 0x40042e, 0x400628, 0x400b4b, 0x400b56, 0x4037bc, 0x403874, 0x4039a1]

/-- `ACTIVE` (`0x44e001`) and the eight bytes of the child slot (`[0x451098, 0x4510a0)`). -/
def ChildSlotAddress (a : Nat) : Prop :=
  a = 0x44e001 ∨ (0x451098 ≤ a ∧ a < 0x4510a0)

/-- The source facts at every earlier edge of `h`, in the form the history induction passes down. -/
def PastSrc (Src : List Edge → KernelState → Prop) (h : List Edge) : Prop :=
  ∀ {pre : List Edge} {x : Edge} {tail : List Edge}, h = pre ++ x :: tail → Src pre x.before

/-- **Routed.** Single-step preservation of `ACTIVE` and the child slot, in
`BssFdSlotsStep`'s shape: every accepted step that is not a selected PID-1 instruction in
`childSlotWriterPCs` preserves every byte of `ChildSlotAddress`. (No `pipe2` clause: its
outputs land in `SESSION.pipes`, below `0x451098`.) Generic in the source predicate `Src`
(the supplier takes `Sub.Kept.Parts`), required at the endpoint and at every earlier edge. -/
def ChildSlotStep (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → Src h s → PastSrc Src h →
    Engine.step P s d = .next u es →
    (∀ i, d = .run i → Control.selected s → s.RIP ∉ childSlotWriterPCs) →
    ∀ a, ChildSlotAddress a → Control.gateByte u a = Control.gateByte s a

/-- **Routed.** `0x400b4b` (slot := 0) runs once, before the attempt loop, so no child is
outstanding there. Route: `Extra/Session`'s `InitialRecordFacts` (monitor at `.attest`, no active
attempt) and `Launch.outstandingChild_eq_active`. -/
def BootSlotClear (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Src h s → PastSrc Src h →
    Control.selected s → s.RIP = 0x400b4b → outstandingChild h = none

/-- **Routed.** `ACTIVE := 1` at `0x400b56` precedes every fork issue. -/
def ForkArmed (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Src h s → PastSrc Src h →
    Control.selected s → s.RIP = 0x400214 → s.regValue .rax = 57 → Control.gateByte s 0x44e001 = some 1

/-- `PastSrc` at a prefix, from `PastSrc` at the whole history. -/
theorem PastSrc.prefix {Src : List Edge → KernelState → Prop} {h pre : List Edge} {x : Edge}
    {tail : List Edge} (past : PastSrc Src h) (cut : h = pre ++ x :: tail) : PastSrc Src pre := by
  intro p y t eq
  exact past (pre := p) (x := y) (tail := t ++ x :: tail) (by rw [cut, eq]; simp)

/-- A completed PID-1 `wait4` on `tid` returned a negative value. -/
def FailedOn (h : List Edge) (tid : Tid) : Prop :=
  ∃ (m : Nat) (x : Edge) (c : Call) (n : Int), h[m]? = some x ∧ x.call = some c ∧
    c.tid = pid1 ∧ c.nr = 61 ∧ c.result = some n ∧ n < 0 ∧ c.args.arg1 = BitVec.ofNat 64 tid.val

/-- PID 1 has executed the terminal scrub instruction. -/
def Wiped (h : List Edge) : Prop :=
  ∃ e ∈ h, (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ e.before.RIP = 0x4000a7

/-- The tracked child is still owed a collecting `wait4`: outstanding, and no PID-1 `wait4` on
it has failed. (The terminal `gate_stop` tail is a window of the invariant, not a `Live` case.) -/
def Live (h : List Edge) (tid : Tid) : Prop :=
  outstandingChild h = some tid ∧ ¬ FailedOn h tid

/-- **Routed (`Extra.KernelStop.pid1WaitBlockedKept`).** Only `.resume pid1`
completes a blocked PID-1 `wait4`: every other accepted step keeps the entry. -/
def Pid1WaitBlockedKept : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState}
    {es : List Event} {task : Task} {entry : SyscallEntry} {wait : Wait},
    Invariant installed h s w → Engine.step P s d = .next u es →
    s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    Engine.syscallNumber entry.context = 61 → (∀ a, d ≠ .resume pid1 a) →
    ∃ t', u.external.task? pid1 = some t' ∧ Coverage.Carries t'.phase entry

/-- **Routed (`Sub.KfFields.PendingCurrent.of_prefix`).** A pending PID-1 call holds
the CPU: PID 1 is current. -/
def Pid1PendingCurrent : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {task : Task} {entry : SyscallEntry},
    Invariant installed h s w → (∀ x ∈ h, MachineInv x.before) →
    s.external.task? pid1 = some task → task.phase = .syscall entry →
    s.external.current = some pid1

/-- **Routed (`Sub/MTruncate/WaitResult.lean`).** A completed PID-1 `wait4` on an
exact PID with no options returns that PID or a negative value. -/
def Pid1WaitExactResult (Src : List Edge → KernelState → Prop) : Prop :=
  ∀ {h : List Edge} {w : Cursor} {e : Edge} {c : Call} {n : Int} {tid : Tid},
    Invariant installed h e.before w → Src h e.before → Engine.step P e.before e.decision = .next e.after e.events →
    e.call = some c → c.tid = pid1 → c.nr = 61 → c.args.arg1 = BitVec.ofNat 64 tid.val →
    c.args.arg3 = 0 → 1 < tid.val → tid.val < pidMaxLimit → c.result = some n → 0 ≤ n →
    n = Int.ofNat tid.val

theorem FailedOn.mono {h : List Edge} {tid : Tid} (g : List Edge) (old : FailedOn h tid) :
    FailedOn (h ++ g) tid := by
  obtain ⟨m,x,c,n,at_,rest⟩ := old
  refine ⟨m,x,c,n,?_,rest⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
  exact at_

theorem Wiped.mono {h : List Edge} (g : List Edge) (old : Wiped h) : Wiped (h ++ g) := by
  obtain ⟨e,mem,rest⟩ := old
  exact ⟨e,List.mem_append_left _ mem,rest⟩

end ProvableZdr.Gate.Proof.Sub.MTruncate
