import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WalkMain
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WalkProto
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.WalkWrap
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CallMarker
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CallSocket
import ProvableZdr.Gate.Contracts.Boot.Prefix

/-! # The boot ledger (an `InvariantExtra` component)

`BootLedger h s` (`BootLedger/Defs.lean`): while the trace is still in the boot prefix
(`siteAt h s = .boot`), PID 1 is the only task, the monitor is still in the attestation phase,
and every position PID 1 occupies satisfies its boot row.

`bootLedger_init` is the boot case and `bootLedger_step` covers each accepted edge. The step
takes the source components it uses explicitly, so the single induction in `InvariantExtra`
calls it without a cycle. This module sits below `Machine/Extra.lean` and does not import
`Machine/Invariant.lean`.

The step splits on the edge: a selected PID-1 instruction walks the rows (`walk_main`,
`walk_proto`, `walk_wrap` by call chain); any other edge either finds PID 1 carrying a call
issued in a wrapper (`carried_step_marker`, `carried_step_socket`) or keeps its visible
context (`visible_step`). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

/-- The two boot-state projections consumed by the PID-1 site ledger. -/
theorem BootState.phaseSession {h s} (st : BootState h s) :
    (monAt installed h).session.phase = .attest ∧
      rawAt installed h = ByteArray.empty :=
  ⟨st.phase, st.session⟩

/-- A boot-prefix target has a boot-prefix source, and the target enters no site. -/
theorem boot_source {h s d u es} (site : siteAt (h ++ [⟨s, d, u, es⟩]) u = .boot) :
    siteAt h s = .boot ∧ enterSite u = none := by
  obtain ⟨enterU, all⟩ := (siteAt_boot_iff _ _).mp site
  exact ⟨(siteAt_boot_iff h s).mpr
    ⟨all _ (List.mem_append_right _ (List.mem_singleton_self _)),
     fun e m => all e (List.mem_append_left _ m)⟩, enterU⟩

/-- A selected PID-1 instruction. -/
theorem run_step {h s w i u es} (inv : Invariant installed h s w) (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (target : MachineInv u) (st : BootState h s) (enterU : enterSite u = none)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    BootState (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨only, phase, session⟩ := run_state inv parts active step st
  have row := st.rows.1 active
  refine BootState.of_rows only phase ?_ session (InputBuffer.pending_snoc st.pending rfl)
  rcases bootRow_chain row with c | c | c | c
  · exact walk_main inv parts past target active step enterU (.inl c) row
  · exact walk_main inv parts past target active step enterU (.inr c) row
  · exact walk_proto inv parts past target active step enterU c row
  · exact walk_wrap inv parts past target active step enterU c row

/-- The saved row of a carried call. -/
theorem carried_row {h s task entry} (st : BootState h s)
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    ∃ mode, bootRow h s mode (Pid1Prov.savedIssueContext entry) := by
  obtain ⟨_, sys, blocked, interrupted⟩ := st.rows.2 task found
  rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩
  · exact ⟨_, sys entry ph⟩
  · exact ⟨_, blocked entry wait ph⟩
  · exact ⟨_, interrupted entry code ph⟩

/-- Boot-ledger step theorem. The source components are explicit: `parts` and its archive
`past` (as for the kept-since engine), and the prior-transfer census. -/
theorem bootLedger_step {h s w d u es} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (transfers : PriorTransfers h) (old : BootLedger h s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) : BootLedger (h ++ [⟨s, d, u, es⟩]) u := by
  intro site'
  obtain ⟨site, enterU⟩ := boot_source site'
  have st := old site
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact run_step inv parts past target st enterU active step
  have notOwn : ∀ i, d = .run i → ¬ Control.selected s := fun i hd sel => own ⟨i, hd, sel⟩
  by_cases carrying : ∃ task entry, s.external.task? pid1 = some task ∧
      Coverage.Carries task.phase entry
  · obtain ⟨task, entry, found, carries⟩ := carrying
    obtain ⟨_, row⟩ := carried_row st found carries
    rcases carried_chain inv parts found carries row with c | c
    · exact carried_step_marker inv parts past target st site enterU step notOwn found carries transfers c
    · exact carried_step_socket inv parts past target st site enterU step notOwn found carries transfers c
  · exact visible_step inv parts past target st site enterU step notOwn
      (fun task entry found carries => carrying ⟨task, entry, found, carries⟩)

end ProvableZdr.Gate.Proof.Boot
