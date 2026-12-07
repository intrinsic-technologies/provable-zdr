import ProvableZdr.Gate.Contracts.Coverage.MachineFields
import ProvableZdr.Gate.Proof.Machine.Child

/-! # `ForkFacts.waitRegisters` from the saved PID-1 context

Every completed PID-1 call reads its number and arguments from the entry PID 1's task saved: the
pending entry on a reply, the blocked entry on a resume. `MachineInv.pid1Ctx` says that entry is a
measured one, so the call's registers are those of a wrapper row.

Two clauses are missing from the frozen fields, and `fork_facts_waitRegisters` takes them as its
premises:

* `Coverage.Pid1CallRegisters` has no clause for `wait4` (61). The row is
  `⟨0x400260, 0x400270, 61, #v[.incoming 7, .incoming 6, .constant 0, .constant 0, ..]⟩`
  (`Contracts/SyscallSites/Registers.lean`), so `nr = 61 → a.arg3 = 0 ∧ a.arg4 = 0` is what the
  wrapper gives.
* No field says PID 1 has no rseq registration (`task.rseq = none ∧ task.rseqNotify = false`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The saved entry a completed PID-1 call was read from. -/
theorem pid1_call_entry {e : Edge} {c : Call} (observed : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.args = Engine.syscallArguments entry.context := by
  obtain ⟨s, d, u, es⟩ := e
  cases d <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [Edge.call, cur] at observed
    | some tid =>
      cases found : s.external.pendingSyscall? tid with
      | none => simp [Edge.call, cur, found] at observed
      | some ref =>
        simp [Edge.call, cur, found] at observed
        subst c
        change tid = pid1 at who
        subst tid
        obtain ⟨_, task, phase⟩ := pendingSyscall_lookup ref
        exact ⟨ref.task, ref.entry, task, .inl phase, rfl, rfl⟩
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [Edge.call, found] at observed
    | some t =>
      cases ph : t.phase <;> simp [Edge.call, found, ph] at observed
      subst c
      change tid = pid1 at who
      subst tid
      exact ⟨t, _, found, .inr ⟨_, ph⟩, rfl, rfl⟩

/-- A completed PID-1 call has the registers of a measured wrapper row. -/
theorem pid1_call_measured {e : Edge} {c : Call} (ctx : Coverage.Pid1Ctx e.before)
    (observed : e.call = some c) (who : c.tid = pid1) :
    ∃ pc, Coverage.Pid1CallRegisters pc c.nr c.args := by
  obtain ⟨task, entry, found, phase, nr, args⟩ := pid1_call_entry observed who
  have measured : Coverage.MeasuredEntry entry := by
    rcases phase with pending | ⟨wait, blocked⟩
    · exact ctx.pending found pending
    · exact ctx.blocked found blocked
  obtain ⟨pc, _, registers, _⟩ := measured
  exact ⟨pc, nr ▸ args ▸ registers⟩

/-- `ForkFacts.waitRegisters` at one PID-1 `wait4` edge, from the two missing clauses. -/
theorem fork_facts_waitRegisters {e : Edge} {c : Call} (ctx : Coverage.Pid1Ctx e.before)
    (observed : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (waitRow : ∀ pc a, Coverage.Pid1CallRegisters pc 61 a → a.arg4 = 0)
    (noRseq : ∀ t, e.before.external.task? pid1 = some t → t.rseq = none ∧ t.rseqNotify = false) :
    c.args.arg4 = 0 ∧
      ∀ t, e.before.external.task? pid1 = some t → t.rseq = none ∧ t.rseqNotify = false := by
  obtain ⟨pc, registers⟩ := pid1_call_measured ctx observed who
  exact ⟨waitRow pc c.args (nr ▸ registers), noRseq⟩

end ProvableZdr.Gate.Proof
