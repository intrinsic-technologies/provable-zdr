import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentIsolation

/-! # The step supplier of the `parentIsolation` field

`InvariantExtra` carries `KernelFrame.ParentIsolation s.external` (field `parentIsolation`) in the
single history induction: every backed mapping of PID 1's space is isolated. The base is
`ParentIsolation.boot`; the step is `parentIsolation_step_of`. This module imports only
`KernelFrame/ParentIsolation`, so `Machine/Extra` and `Machine/PendingFork` can import it.

`parentIsolation_step_of` is the step with the four open step kinds as explicit hypotheses
(`OwnRunIsolation`, `Pid1ReplyIsolation`, `ChildReplyIsolation`, `ResumeIsolation`); the field's
wiring threads or holds them (no new `sorry`). -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-! ## The open step kinds -/

/-- Premise: PID 1's own instruction keeps
the isolation. Why true: a run edits space 0 only by stores into existing pages, a write repair
or a stack growth into fresh private pages (`KernelFrame.RunEdits`); the fresh pages are above
the cursor, so no other space and no file holds them. -/
def OwnRunIsolation : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → Control.selected s →
    KernelFrame.ParentIsolation s.external → Engine.step P s (.run i) = .next u es →
    KernelFrame.ParentIsolation u.external

/-- PID 1's pending `mmap` carries the gate's literal arguments (an anonymous probe above the
user range). A hypothesis of `Pid1ReplyIsolation`: a private file `mmap` would back space-0 pages
with file pages, and `MachineInv` has no `mmap` clause. Supplied inside the induction from the
source facts by `IsolationProof.pid1MmapArguments_of_source`
(`Pid1Prov.mmapArguments_at_reply`). -/
def Pid1MmapArguments (k : KernelData) : Prop :=
  ∀ call : KernelData.PendingSyscall k pid1, k.pendingSyscall? pid1 = some call →
    Engine.syscallNumber call.entry.context = 9 →
    LinuxUser.Syscalls.Memory.Mmap.Arguments.decode (Engine.syscallArguments call.entry.context) =
      ⟨0x800000000000, 0x1000, 0, 0x100022, 0xffffffffffffffff, 0⟩

/-- Premise: a reply to PID 1's own call,
other than a fork that returns a child, keeps the isolation. Why true: PID 1's `mmap`, `brk`
and fault-in take fresh pages; `mprotect` and `munmap` keep or drop existing backings; a private
file page is copied (`copyFilePage`) before PID 1 maps it; a failed fork creates no space. -/
def Pid1ReplyIsolation : Prop :=
  ∀ {h s w answers u es}, Invariant installed h s w → MachineInv s → PrefixData s.external →
    Pid1MmapArguments s.external → s.external.current = some pid1 → KernelFrame.ParentIsolation s.external →
    Engine.step P s (.reply answers) = .next u es →
    (∀ args (tid : Tid), (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩ → ¬ 1 < tid.val) →
    KernelFrame.ParentIsolation u.external

/-- Premise: a reply to another task (its
syscall, an exit stage or a clone start) keeps the isolation. Why true: these edit the caller's
space, never space 0 (`ParentBssValid.pid1Space`; children have their own spaces), and take only
fresh pages; an exit releases the caller's pages. -/
def ChildReplyIsolation : Prop :=
  ∀ {h s w answers u es}, Invariant installed h s w → MachineInv s → PrefixData s.external →
    s.external.current ≠ some pid1 → KernelFrame.ParentIsolation s.external →
    Engine.step P s (.reply answers) = .next u es → KernelFrame.ParentIsolation u.external

/-- Premise: a resume keeps the isolation.
Why true: a retried blocked call copies bytes into existing pages (or a grown stack's fresh
pages) of the caller and edits the kernel's tables (`KernelFrame.ResumeFrame`). -/
def ResumeIsolation : Prop :=
  ∀ {h s w tid answers u es}, Invariant installed h s w → MachineInv s →
    KernelFrame.ParentIsolation s.external → Engine.step P s (.resume tid answers) = .next u es →
    KernelFrame.ParentIsolation u.external

/-! ## The step -/

/-- The isolation gives the file disjointness of PID 1's backings. -/
theorem backingDisjoint_of_isolation {k : KernelData} (iso : KernelFrame.ParentIsolation k) :
    Control.ParentBackingDisjoint k :=
  fun sp vm a m pb mapped back => (iso sp vm a m pb mapped back).2.2

/-- One edge keeps the isolation, from the source facts only (`Invariant`, `MachineInv` and
`PrefixData` at the source, and the source isolation). This is the step supplier of the
`InvariantExtra` field that carries the isolation in the single history induction; the base is
`KernelFrame.ParentIsolation.boot`. Proved cases: a positive fork (its file disjointness input
is a part of the isolation itself, its BSS input is `PrefixData`'s), a peer instruction, a switch
and a network event; trigger and external reap are never accepted. The other step kinds are the
four explicit premises. -/
theorem parentIsolation_step_of (ownRun : OwnRunIsolation) (pid1Reply : Pid1ReplyIsolation)
    (childReply : ChildReplyIsolation) (resume : ResumeIsolation) :
    ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → PrefixData s.external →
      Pid1MmapArguments s.external →
      KernelFrame.ParentIsolation s.external → Engine.step P s d = .next u es →
      KernelFrame.ParentIsolation u.external := by
  intro h s w d u es inv mi pk margs iso step
  cases d with
  | run i =>
    by_cases sel : Control.selected s
    · exact ownRun inv mi sel iso step
    · exact KernelFrame.ParentIsolation.peer_run mi iso sel step
  | schedule t => exact KernelFrame.ParentIsolation.schedule mi iso step
  | network id ev => exact KernelFrame.ParentIsolation.network iso step
  | resume t a => exact resume inv mi iso step
  | reply a =>
    by_cases fork : ∃ (args : Syscalls.RawArguments) (tid : Tid), (Edge.mk s (.reply a) u es).call =
        some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩ ∧ 1 < tid.val
    · obtain ⟨args, tid, seen, child⟩ := fork
      exact KernelFrame.ParentIsolation.fork inv mi pk.bssValid
        (backingDisjoint_of_isolation iso) step seen child
    · have notFork : ∀ args (tid : Tid), (Edge.mk s (.reply a) u es).call =
          some ⟨pid1, 57, args, some (Int.ofNat tid.val)⟩ → ¬ 1 < tid.val :=
        fun args tid seen child => fork ⟨args, tid, seen, child⟩
      by_cases cur : s.external.current = some pid1
      · exact pid1Reply inv mi pk margs cur iso step notFork
      · exact childReply inv mi pk cur iso step
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
