import ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScanRun
import ProvableZdr.Gate.Proof.Sub.KfFields.PendingCurrent
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScan
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Kept

/-- An actual instruction at the end of a six-word scan, with both endpoints selected. -/
def ScanExit (e : Edge) : Prop :=
  (∃ i, e.decision = .run i) ∧ Control.selected e.before ∧ Control.selected e.after ∧
    (e.before.RIP.toNat, e.after.RIP.toNat) ∈ scanEnds

private theorem keep_position {h g ctx} (same : callSites g = callSites h)
    (old : Position h ctx) : Position g ctx := by
  obtain ⟨p, mem, lo, hi, stack⟩ := old
  exact ⟨p, mem, lo, hi, same ▸ stack⟩

/-- Bringing a carried fork back into view records a fork on this edge. -/
private theorem fork_record {h s w d u es t entry ctx}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some t) (carry : Coverage.Carries t.phase entry)
    (num : (Engine.syscallNumber entry.context).toNat = 57)
    (shown : Control.scrubContext u = some ctx) : ∃ c, (Edge.mk s d u es).call = some c ∧ c.nr = 57 := by
  rcases carry with ph | ⟨wait, blocked⟩ | ⟨code, interrupted⟩
  · have cur := KfFields.PendingCurrent.of_prefix inv src.prefixMachine found ph
    by_cases rep : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := rep
      obtain ⟨ref, pending, _, eq⟩ := pendingSyscall?_of cur found ph
      simp [Edge.call, cur, pending, eq, num]
    · obtain ⟨_, kept, _⟩ := pending_nonreply_frame cur found ph (fun a dec => rep ⟨a, dec⟩) step
      exact (not_carries_of_shown shown kept (.inl ph)).elim
  · exact (src.machine.pid1Ctx.blocked_number found blocked num).elim
  · exact (src.machine.pid1Ctx.not_interrupted found interrupted).elim

/-- Every accepted edge keeps PID 1 in the region or executes one of the four
scan exits, as long as the edge records no fork. -/
theorem step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : State h s) (ran : Engine.step P s d = .next u es)
    (noFork : ∀ c, (Edge.mk s d u es).call = some c → c.nr ≠ 57) :
    State (h ++ [⟨s,d,u,es⟩]) u ∨ ScanExit ⟨s,d,u,es⟩ := by
  by_cases exit_ : ScanExit ⟨s,d,u,es⟩
  · exact .inr exit_
  left
  intro ctx here
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    obtain ⟨p, mem, on⟩ := old _ (here_capture active)
    have bounds : ∀ p ∈ spans, 0x400000 ≤ p.lo ∧ p.hi < 0x407000 := by decide
    have gate := inv.endpoint.refined.machine.gateAt active (Nat.le_trans (bounds p mem).1 on.1)
      (Nat.lt_of_le_of_lt on.2.1 (bounds p mem).2)
    rcases own_step inv src active gate ran ⟨p, mem, on⟩ ctx here with inside | edge
    · exact inside
    · exfalso
      rcases pid1_run_row_or_syscall inv active ran with row | ⟨t, en, found, ph, issued⟩
      · have sel : Control.selected u := ⟨row.current.trans active.1, row.task ▸ active.2⟩
        obtain rfl := here_selected sel here
        exact exit_ ⟨⟨i, rfl⟩, active, sel, edge⟩
      · obtain rfl := Here.unique here (.inr ⟨t, en, found, .inl ph, rfl⟩)
        have saved : (Pid1Prov.savedIssueContext en).RIP = s.RIP := by
          change en.returnPoint.rip - 2 = s.RIP
          rw [issued.ret]; exact BitVec.add_sub_cancel _ _
        rw [saved] at edge
        exact (by decide : ∀ p ∈ scanEnds, p.1 ≠ p.2) _ edge rfl
  · obtain ⟨frame, keep⟩ := nonPid1Frame_step Pid1Stack.handlers inv src.machine ran
      (fun i dec sel => own ⟨i, dec, sel⟩)
    have sites : callSites (h ++ [⟨s,d,u,es⟩]) = callSites h := by
      apply callSites_of; rw [callStack_snoc, keep]; rfl
    rcases here with shown | ⟨t, entry, found, carries, rfl⟩
    · rcases frame.visible ctx shown with prev | ⟨t, entry, v, was, carries, rfl⟩
      · exact keep_position sites (old _ (.inl prev))
      · obtain ⟨p, mem, on⟩ := old _ (.inr ⟨t, entry, was, carries, rfl⟩)
        obtain ⟨pc, rip, regs, _⟩ := Pid1Stack.measured_of_carries src.machine was carries
        have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
          change entry.returnPoint.rip - 2 = pc
          rw [rip]; exact BitVec.add_sub_cancel _ _
        obtain ⟨_, small, _⟩ := syscall_fn regs.row
        have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
          rw [Census.syscallComplete_rip, rip]
          exact Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
        have chk := checked_at mem (saved ▸ has_of_on on) (sys_row regs.row)
        simp only [successorOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at chk
        rcases chk with covered | ⟨issue, _⟩
        · apply covers_sound (k := p.chain)
          · rw [back]; exact covered
          · rw [sites]; exact on.2.2
        · have number : ∀ r ∈ Coverage.syscallRows, r.1 = 0x400214 → r.2 = 57 := by decide
          obtain ⟨c, call, nr⟩ := fork_record inv src ran was carries (number _ regs.row issue) shown
          exact (noFork c call nr).elim
    · obtain ⟨prev, was, held⟩ := frame.carries t entry found carries
      exact keep_position sites (old _ (.inr ⟨prev, entry, was, held, rfl⟩))

end ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScan
