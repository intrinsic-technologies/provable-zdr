import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryCaller
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRun
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistorySchedule
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- When PID 1 has a wait4 entry at the source, its successor still holds a saved entry. -/
def KeepsWait4Entry (s u : KernelState) : Prop :=
  ∀ t e, s.external.task? pid1 = some t → entryOf t.phase = some e →
    Engine.syscallNumber e.context = 61 → ∀ next, u.external.task? pid1 = some next →
      entryOf next.phase ≠ none

theorem KeepsWait4Entry.of_phases {s u : KernelState}
    (eq : (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase) :
    KeepsWait4Entry s u := by
  intro t e row saved _ next now gone
  rw [now,row,Option.map_some,Option.map_some] at eq
  rw [Option.some.inj eq,saved] at gone
  cases gone

/-- Only an unselected parent's saved entry needs a foreign reply or retry frame.
The caller's own reply and retry record the result, and all passive decisions preserve the entry. -/
theorem wait4_release_of_peer_handlers {h s d u es} (stop : KernelStop h s) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (peerReply : ∀ a, d = .reply a → s.external.current ≠ some pid1 → KeepsWait4Entry s u)
    (peerRetry : ∀ tid a, d = .resume tid a → tid ≠ pid1 → KeepsWait4Entry s u) :
    ∀ t entry, s.external.task? pid1 = some t → entryOf t.phase = some entry →
      Engine.syscallNumber entry.context = 61 → ∀ next, u.external.task? pid1 = some next →
      entryOf next.phase = none → CompletedWait4 ⟨s,d,u,es⟩ := by
  intro t entry row saved nr next now gone
  by_cases cur : s.external.current = some pid1
  · have good := (mi.pid1.settled _ row).phase
    have pending : t.phase = .syscall entry := by
      obtain ⟨_,facts⟩ := mi.procs
      cases ph : t.phase <;> simp_all [entryOf,GoodPhase]
      exact (Procs.blocked_off_current facts.tasks row ph cur).elim
    exact wait4_release_pending mi cur row pending nr step now gone
  · have disallow : KeepsWait4Entry s u → False := fun kept => kept t entry row saved nr next now gone
    cases d with
    | run i => exact (disallow (.of_phases (run_peer_phase mi cur step))).elim
    | schedule tid => exact (disallow (.of_phases (schedule_saved_phase mi row saved step))).elim
    | resume tid a =>
      by_cases parent : tid = pid1
      · subst tid; exact wait4_release_resume stop mi row saved nr step now gone
      · exact (disallow (peerRetry tid a rfl parent)).elim
    | reply a => exact (disallow (peerReply a rfl cur)).elim
    | network id v =>
      obtain ⟨tasks,_,_,_⟩ := network_child_tables step
      exact (disallow (.of_phases (by simp only [KernelData.task?,tasks]))).elim
    | externalPipeEnd _ | reapExternal _ | trigger _ _ => exact (KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.Extra.KernelStop
