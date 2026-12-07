import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.Frame
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Edges
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.SessionInput

/-! # Boot ledger: edges while PID 1 carries a boot call (marker group)

PID 1 carries a call (pending, blocked or interrupted) issued from a `wrapperRow` position with
`callers h` in `markerChains`: the marker `open`, the marker and EOF `read`s, the marker `close`, the paging `mmap` probe and the NSM `open`. Any accepted edge that is not a
selected PID-1 instruction: the reply or retry that completes the call (PID 1 returns to the
wrapper's RET row with the result in `rax`), one that blocks or keeps it, or another decision
(network, timer, schedule) that leaves it carried.

The step-level facts are `K2a.edge_facts` (no `socket` call, no socket output, PID 1 alone,
`MarkerOnly` kept outside the NSM `open`, the observer's phase kept). The positions follow
`Census.nonPid1Frame_step`: a visible context of the target is the completion of the carried
call (`K2a.row_complete`, the wrapper's `ret`), and a carried call of the target is the same call
(`K2a.row_transport`). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- Step lemma for `bootLedger_step`. -/
theorem carried_step_marker {h s w d u es task entry} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (st : BootState h s) (site : siteAt h s = .boot)
    (enterU : enterSite u = none) (step : Engine.step P s d = .next u es)
    (notOwn : ∀ i, d = .run i → ¬ Control.selected s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (transfers : PriorTransfers h) (chain : callers h ∈ markerChains) :
    BootState (h ++ [⟨s, d, u, es⟩]) u := by
  have mi := parts.machine
  -- the saved row and the measured `SYSCALL` of the carried call
  have row : ∃ mode, bootRow h s mode (Pid1Prov.savedIssueContext entry) := by
    obtain ⟨_, sys, blocked, interrupted⟩ := st.rows.2 task found
    rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩
    · exact ⟨_, sys entry ph⟩
    · exact ⟨_, blocked entry wait ph⟩
    · exact ⟨_, interrupted entry code ph⟩
  obtain ⟨mode, row⟩ := row
  have k : Carried h s w d u es task entry :=
    ⟨inv, parts, past, target, st, site, enterU, step, notOwn, found, carries, transfers⟩
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have savedRip : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  have msite : K2a.MarkerSite (callers h) (Pid1Prov.savedIssueContext entry).RIP.toNat
      (Engine.syscallNumber entry.context).toNat :=
    K2a.site_of_row chain row (savedRip ▸ regs.row)
  have facts := K2a.edge_facts k chain row msite
  have fresh : Stage.fresh.Holds (h ++ [⟨s, d, u, es⟩]) :=
    K2a.fresh_step facts.calls facts.out (K2a.row_unfold chain row).1
  have same : callers (h ++ [⟨s, d, u, es⟩]) = callers h := by
    unfold callers
    rw [Sub.Pid1Table.stack_kept h notOwn]
  have marker : callers h ≠ K2a.nsmChain → MarkerOnly s → MarkerOnly u := facts.marker
  -- PID 1 shows no context at the source: it carries a call
  have hidden : Control.scrubContext s = none := by
    rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩ <;>
      simp [Control.scrubContext, found, ph, bind, Option.bind]
  have unique : ∀ {p : Task.Phase} {e1 e2}, Coverage.Carries p e1 → Coverage.Carries p e2 →
      e1 = e2 := by
    intro p e1 e2 one two
    rcases one with rfl | ⟨w1, rfl⟩ | ⟨c1, rfl⟩ <;>
      rcases two with h2 | ⟨w2, h2⟩ | ⟨c2, h2⟩ <;> cases h2 <;> rfl
  have ret : ∀ v, (entry.complete v).RIP.toNat =
      (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 := by
    intro v
    have small := msite.pc_lt
    rw [Census.syscallComplete_rip, rip]
    rw [savedRip] at small ⊢
    change (pc + 2).toNat = _
    rw [BitVec.toNat_add]
    have two : (2 : BitVec 64).toNat = 2 := rfl
    rw [two]
    omega
  refine BootState.of_rows facts.only (K2a.phase_step facts.phase st.phase) ?_
    ((K2a.raw_step facts.out).trans st.session) (InputBuffer.pending_snoc st.pending (k.markerNoSessionInput chain row msite))
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have done : ∀ ctx, Control.scrubContext u = some ctx →
      bootRow (h ++ [⟨s, d, u, es⟩]) u .running ctx := by
    intro ctx shown
    rcases frame.visible ctx shown with prev | ⟨old, entry', v, was, carried, rfl⟩
    · rw [hidden] at prev; cases prev
    · obtain rfl : old = task := Option.some.inj (was.symm.trans found)
      obtain rfl : entry' = entry := unique carried carries
      exact K2a.row_complete chain same fresh marker row msite (ret v)
  have kept : ∀ t entry' mode', mode'.blocked? = false → u.external.task? pid1 = some t →
      Coverage.Carries t.phase entry' →
      bootRow (h ++ [⟨s, d, u, es⟩]) u mode' (Pid1Prov.savedIssueContext entry') := by
    intro t entry' mode' ok foundU carriedU
    obtain ⟨old, was, carried⟩ := frame.carries t entry' foundU carriedU
    obtain rfl : old = task := Option.some.inj (was.symm.trans found)
    obtain rfl : entry' = entry := unique carried carries
    exact K2a.row_transport chain same fresh marker row ok
  -- PID 1 waits neither before (its marker-group row is never blocked) nor after the edge
  have srcOk : ∀ t, s.external.task? pid1 = some t → ∀ e', ¬ ChildWaiting t.phase e' := by
    intro t found' e' waiting
    obtain ⟨_, _, blocked, interrupted⟩ := st.rows.2 t found'
    rcases waiting with ⟨wait, ph⟩ | ⟨code, ph⟩
    · cases K2a.row_settled chain (blocked e' wait ph)
    · cases K2a.row_settled chain (interrupted e' code ph)
  have settled := facts.settled srcOk
  refine ⟨fun sel => done _ (Control.activeContext sel.1 sel.2), fun t foundU =>
    ⟨fun ctx ph => done ctx (Sub.Pid1Stack.scrub_of_parked foundU ph),
     fun entry' ph => kept t entry' _ rfl foundU (.inl ph),
     fun entry' wait ph => (settled t foundU entry' (.inl ⟨wait, ph⟩)).elim,
     fun entry' code ph => (settled t foundU entry' (.inr ⟨code, ph⟩)).elim⟩⟩

end ProvableZdr.Gate.Proof.Boot
