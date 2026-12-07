import ProvableZdr.Gate.Proof.Pid1Prov.Open
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ParentSlot
import ProvableZdr.Gate.Proof.Sub.Pid1Table.Rows

/-! # The PID-1 table across every edge that is not PID 1's own instruction

The carrier `Sub.Pid1Stack.Pid1Table h s` says that
`gateTable` holds at each position PID 1 can occupy: (1) its live registers while it is
selected, (2) its parked context, (3) the issuing `SYSCALL` of its pending, blocked or
interrupted call. This module proves its step for every accepted edge that is not a selected
PID-1 instruction: another task's instruction, a switch, a reply, a retry, a network event.

* `parked_table_step` (c): a row that holds for a visible context (selected or parked) keeps
  holding for the same context after the edge. This covers a parked context that stays parked,
  a selected PID 1 that is switched out, and a parked context that is restored as `capture u`.
  A row's fixed words are in PID 1's BSS, which the edge keeps (`KernelFrame.peer_bss_byte`).
  Its return-slot words are kept by `ReturnSlotsKept`, which has two suppliers: `LiveFrames`
  at both endpoints (`returnSlots_of_live`), or the live slots lying in the BSS
  (`returnSlots_of_frames`, from `Sub.Pid1Stack.frame_slot_bounds`).
* `saved_table_step` (c): the row at the issuing `SYSCALL` of a call PID 1 carries keeps holding
  while the call stays pending or blocked, including a retry that blocks again. That row reads
  no memory, so PID 1's own reply or retry may write anything.
* `syscall_table_return` (b): when a pending or blocked PID-1 call completes, the row at its
  return point holds for the completed context `entry.complete v`.
* `nonRun_table_step`: all three, in the carrier's clause shape, from `LiveFrames` at both
  endpoints; `nonRun_table_step_of_frames` is the same from the live-slot bounds at the source.
  `Census.nonPid1Frame_step` gives the position split: each visible context of the target was
  visible at the source or is a completed carried call, and each carried call of the target was
  carried at the source. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

namespace Sub.Pid1Table

/-- An edge that is not a selected PID-1 instruction keeps the outstanding call stack. -/
theorem stack_kept {s d u es} (h : List Edge) (notOwn : ∀ i, d = .run i → ¬ Control.selected s) :
    callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
  have keep : stackChange ⟨s, d, u, es⟩ = .keep := by
    cases d with
    | run i =>
      unfold stackChange
      dsimp only
      rw [ite_eq_right]
      intro ⟨sel, _⟩
      exact notOwn i rfl sel
    | _ => rfl
  rw [callStack_snoc, keep]
  rfl

/-- Such an edge runs no PID-1 instruction. -/
theorem idle_of_notOwn {s d u es} (notOwn : ∀ i, d = .run i → ¬ Control.selected s) :
    parentInstruction ⟨s, d, u, es⟩ = none := by
  cases d with
  | run i =>
    have off := notOwn i rfl
    unfold parentInstruction
    dsimp only
    rw [ite_eq_right]
    intro both
    simp only [Bool.and_eq_true, beq_iff_eq] at both
    exact (off both).elim
  | _ => rfl

/-- While PID 1 is visible, an edge that is not its own instruction keeps every word of its
private BSS. -/
theorem bss_word_kept {h s w d u es ctx} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (shown : Control.scrubContext s = some ctx) {a v : Nat} (lo : 0x408000 ≤ a)
    (hi : a + 8 ≤ 0x554728) (word : WordAt s a v) : WordAt u a v := by
  refine ⟨word.1, word.2.1, fun j small => ?_⟩
  have keep := KernelFrame.peer_bss_byte (e := ⟨s, d, u, es⟩) (addr := a + j) inv mi pk noKvm step
    shown (idle_of_notOwn notOwn) ⟨by omega, by omega⟩
  exact keep.trans (word.2.2 j small)

/-- Every byte of every live return slot is the same before and after the edge. -/
def ReturnSlotsKept (h : List Edge) (s u : KernelState) : Prop :=
  ∀ f ∈ callStack h, f.slot.toNat + 8 ≤ 2 ^ 64 → ∀ j < 8,
    Control.gateByte u (f.slot.toNat + j) = Control.gateByte s (f.slot.toNat + j)

/-- The live return slots lie in PID 1's BSS, which the edge keeps while PID 1 is visible. -/
theorem returnSlots_of_frames {h s w d u es ctx} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (shown : Control.scrubContext s = some ctx)
    (frames : ∀ f ∈ callStack h, 0x408000 ≤ f.slot.toNat ∧ f.slot.toNat + 8 ≤ 0x554728) :
    ReturnSlotsKept h s u := by
  intro f member _ j small
  obtain ⟨lo, hi⟩ := frames f member
  exact KernelFrame.peer_bss_byte (e := ⟨s, d, u, es⟩) (addr := f.slot.toNat + j) inv mi pk noKvm
    step shown (idle_of_notOwn notOwn) ⟨by omega, by omega⟩

/-- (c) A table row for a visible context that does not move (selected or parked at the
source), across any accepted edge that is not a selected PID-1 instruction. -/
theorem parked_table_step {h s w d u es} {ctx : ThreadContext} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (kept : ReturnSlotsKept h s u) (shown : Control.scrubContext s = some ctx)
    (facts : HoldsAt gateTable h s ctx) :
    HoldsAt gateTable (h ++ [⟨s, d, u, es⟩]) u ctx := by
  refine HoldsAt.transport (stack_kept h notOwn) (fun cases row c mem slot hit a v at_ word => ?_)
    facts
  rcases gateTable_slots row c mem slot hit with bss | ret
  · obtain ⟨lo, hi⟩ := bss h a at_
    exact bss_word_kept inv mi pk noKvm step notOwn shown lo hi word
  · obtain ⟨f, member, rfl⟩ := ret h a at_
    exact ⟨word.1, word.2.1, fun j small =>
      (kept f member word.2.1 j small).trans (word.2.2 j small)⟩

/-- (c) The table row at the issuing `SYSCALL` of a call PID 1 carries (pending, blocked or
interrupted), across any accepted edge that is not a selected PID-1 instruction. -/
theorem saved_table_step {h s d u es task entry} (mi : MachineInv s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (facts : HoldsAt gateTable h s (Pid1Prov.savedIssueContext entry)) :
    HoldsAt gateTable (h ++ [⟨s, d, u, es⟩]) u (Pid1Prov.savedIssueContext entry) := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have at_ : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  refine HoldsAt.transport (stack_kept h notOwn) (fun cases row c mem => ?_) facts
  rw [at_] at row
  rw [issueRow_slots regs.site row c mem]
  exact wordsKept_nil h s u

/-- (b) The table row at the return point of a completed PID-1 call. The entry is one PID 1
carried at the source: pending, blocked or interrupted. -/
theorem syscall_table_return {s : KernelState} {task entry} (mi : MachineInv s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (v : BitVec 64) (h' : List Edge) (u : KernelState) :
    HoldsAt gateTable h' u (entry.complete v) := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  exact returnPoint_table regs.site ((Census.syscallComplete_rip entry v).trans rip) h' u

/-- The carrier's two conjuncts at a history and state: the selected row, and the parked and
saved rows. -/
abbrev SelectedRow (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → (gateTable (ThreadContext.capture s).RIP.toNat).isSome →
    HoldsAt gateTable h s (ThreadContext.capture s)

abbrev SavedRows (h : List Edge) (s : KernelState) : Prop :=
  ∀ task, s.external.task? pid1 = some task →
    (∀ ctx, task.phase = .parked ctx → (gateTable ctx.RIP.toNat).isSome →
      HoldsAt gateTable h s ctx) ∧
    (∀ entry, (task.phase = .syscall entry ∨ (∃ wait, task.phase = .blocked entry wait) ∨
        ∃ code, task.phase = .interrupted entry code) →
      (gateTable (Pid1Prov.savedIssueContext entry).RIP.toNat).isSome →
      HoldsAt gateTable h s (Pid1Prov.savedIssueContext entry))

/-- The step from any supplier of the live return slots while PID 1 is visible. -/
theorem nonRun_table_core {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external)
    (kept : ∀ ctx, Control.scrubContext s = some ctx → ReturnSlotsKept h s u)
    (selectedRow : SelectedRow h s) (savedRows : SavedRows h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s) :
    SelectedRow (h ++ [⟨s, d, u, es⟩]) u ∧ SavedRows (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have visible : ∀ ctx, Control.scrubContext u = some ctx → (gateTable ctx.RIP.toNat).isSome →
      HoldsAt gateTable (h ++ [⟨s, d, u, es⟩]) u ctx := by
    intro ctx shown row
    rcases frame.visible ctx shown with prev | ⟨oldTask, entry, v, was, carries, rfl⟩
    · refine parked_table_step inv mi pk noKvm step notOwn (kept ctx prev) prev ?_
      by_cases sel : Control.selected s
      · obtain rfl : ctx = ThreadContext.capture s :=
          Option.some.inj (prev.symm.trans (Control.activeContext sel.1 sel.2))
        exact selectedRow sel row
      · obtain ⟨t, was, parked⟩ := Sub.Pid1Stack.parked_of_scrub prev sel
        exact (savedRows t was).1 ctx parked row
    · exact syscall_table_return mi was carries v _ u
  refine ⟨fun sel row => visible _ (Control.activeContext sel.1 sel.2) row, fun task found =>
    ⟨fun ctx parked row => visible ctx (Sub.Pid1Stack.scrub_of_parked found parked) row,
     fun entry carries row => ?_⟩⟩
  obtain ⟨old, was, carried⟩ := frame.carries task entry found carries
  exact saved_table_step mi was carried notOwn ((savedRows old was).2 entry carried row)

/-- The same step from source facts only: every live frame's slot lies in the gate's BSS
(`Sub.Pid1Stack.frame_slot_bounds`). -/
theorem nonRun_table_step_of_frames {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external)
    (frames : ∀ f ∈ callStack h, 0x408000 ≤ f.slot.toNat ∧ f.slot.toNat + 8 ≤ 0x554728)
    (selectedRow : SelectedRow h s) (savedRows : SavedRows h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬ Control.selected s) :
    SelectedRow (h ++ [⟨s, d, u, es⟩]) u ∧ SavedRows (h ++ [⟨s, d, u, es⟩]) u :=
  nonRun_table_core inv mi pk noKvm
    (fun _ shown => returnSlots_of_frames inv mi pk noKvm step notOwn shown frames) selectedRow
    savedRows step notOwn

end Sub.Pid1Table
end ProvableZdr.Gate.Proof
