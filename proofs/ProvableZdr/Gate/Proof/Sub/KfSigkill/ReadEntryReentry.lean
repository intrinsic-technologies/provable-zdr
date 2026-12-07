import ProvableZdr.Gate.Census.Prov.ClockReadChecks
import ProvableZdr.Gate.Census.Prov.LastBranch
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Proof.Machine.Extra.HeaderChild
import ProvableZdr.Gate.Contracts.Cleanup.PauseEntry
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ReadEntryDefs

/-! # `r15 = CONFIG+8` at the record loop's jump

Copy of `Pid1Prov.reentryConfigWord` (`Pid1Prov/RecordReentry.lean`, which imports
`Machine.Extra`), with the source facts taken as `ReadSrc`/`ReadPast`, and a copy of
`Launch.solo_of_selected_noChild` (private in `Contracts/Launch/DeadlinesEntry.lean`, which
imports `Machine.Invariant`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census Census.Prov
open X86 X86Proofs X86.UserProcess Receive Contracts.Wire

/-- Copy of `Launch.solo_of_selected_noChild` (`Contracts/Launch/DeadlinesEntry.lean`). -/
theorem solo_of_selected_noChild {h s w} (inv : Invariant installed h s w)
    (hch : outstandingChild h = none) (sel : Control.selected s) : Solo pid1 s := by
  have dom : ProcessDomain s.external none := hch ▸ inv.endpoint.refined.lifetime.domain
  obtain ⟨t, ht, huser⟩ : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user := by
    cases hlook : s.external.task? pid1 with
    | none => have h2 := sel.2; rw [hlook] at h2; cases h2
    | some t =>
      have h2 := sel.2; rw [hlook] at h2
      cases hp : t.phase <;> simp [hp, Task.Phase.isUser] at h2
      exact ⟨t, rfl, hp⟩
  exact ⟨sel.1, ⟨t, ht, huser⟩, dom.onlyTask, dom.noExternalZombie inv.endpoint.pid1Process⟩

/-- The machine invariant at the source of every edge, from the per-prefix bundle. -/
theorem prefixMachine_of_past {h} (past : ReadPast h) : ∀ e ∈ h, MachineInv e.before := by
  intro e mem
  obtain ⟨pre, post, split⟩ := List.append_of_mem mem
  exact (past split).parts.machine

set_option maxRecDepth 8192 in
/-- Copy of `Pid1Prov.reentryConfigWord`: the last selected instruction before the record-loop
jump reloads R15 from CONFIG+8. Intervening dispatcher decisions preserve the register and its
source word. -/
theorem reentryConfigWord {h s w} (inv : Invariant installed h s w) (src : ReadSrc h s)
    (past : ReadPast h) (on : Control.selected s) (pc : s.RIP.toNat = 0x401146) :
    s.regValue .r15 = memLoad s.external 0x44e010 64 := by
  have here : parentAt s 0x401146 := ⟨_, Control.activeContext on.1 on.2, BitVec.toNat_inj.mp pc⟩
  obtain ⟨pre,e,tail,v,i,split,before,_,selected,run,_,quiet,incoming⟩ :=
    lastBranch inv src.transfers (prefixMachine_of_past past) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) here
  have source : e.before.RIP = 0x40113f := by
    rcases incoming with next | direct
    · rw [show previousStart (0x401146 : BitVec 64).toNat = some 0x40113f by decide +kernel] at next
      exact BitVec.toNat_inj.mp (Option.some.inj next).symm
    · rw [show gateDirectSources (0x401146 : BitVec 64).toNat = [] by decide +kernel] at direct
      contradiction
  obtain ⟨eff,external⟩ := F400980P2.row40113f.step before.endpoint.refined.machine selected source run
  have noStores : pid1Stores e.before i = [] := by
    unfold pid1Stores
    rw [show e.before.RIP = F400980P2.row40113f.pc from source, F400980P2.row40113f.placed]
    simp only [F400980P2.row40113f.emits]
    rfl
  have ext : e.after.external = e.before.external := by rw [noStores] at external; exact external
  have load : e.after.regValue .r15 = memLoad e.before.external 0x44e010 64 := eff.writes
  have nonempty := Cleanup.history_nonempty_of_pc before (by rw [source]; decide)
  have memory := (before.endpoint.refined.wire nonempty).record selected
    (by rw [source]; decide) (by rw [source]; decide)
  have reading : Launch.IsPreRequestPhase (monAt installed pre).session.phase := by
    cases phase : (monAt installed pre).session.phase <;> simp only [phase, RecordMemory] at memory <;>
      first | exact trivial | contradiction
  have noChild := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.HeaderChild
    ProvableZdr.Gate.Proof.Extra.ChildTrack.noChild_of_phase) before reading
  have solo := solo_of_selected_noChild before noChild selected
  have view : SameProcessView e.after s :=
    (privconst% ProvableZdr.Gate.Contracts.CallSetup.LastProtected ProvableZdr.Gate.Proof.CallSetup.recorded_idle_view)
      (last_segment (e := e) (split ▸ inv.reached)).2
      (solo.of_tables (by unfold KernelTables; rw [ext]))
      (fun x mem => (quiet x mem).1)
  rw [register_view view, load, viewWords view, ext]

end ProvableZdr.Gate.Proof.KfSigkill
