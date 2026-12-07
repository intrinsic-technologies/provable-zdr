import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Machine.Extra.Session

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

private theorem noChild_of_phase {h s w} (inv : Invariant installed h s w)
    (phase : Launch.IsPreRequestPhase (monAt installed h).session.phase) :
    outstandingChild h = none := by
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor]
  have clear := (Launch.monAt_monInv installed h inv.endpoint.monitor).preNone phase
  simp [Launch.activeChild,clear]

/-- The record-loop jump is only reachable in one of the four reading
phases. Each has no active monitor attempt, and hence no outstanding child. -/
theorem recordBack_noChild {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = ReleasePC.recordBack) :
    outstandingChild h = none := by
  by_cases empty : h = []
  · rw [empty]; rfl
  have row := (inv.endpoint.refined.wire empty).record sel (by rw [pc]; decide) (Nat.le_of_eq pc)
  apply noChild_of_phase inv
  cases ph : (monAt installed h).session.phase <;> simp only [ph,RecordMemory] at row <;>
    first | exact trivial | exact row.elim

/-- Parent-visible idle decisions keep the recorded child. A real ingress from
the record loop is clear by the monitor, and straight-line header instructions
inherit the previous header cut. The only other predecessor is boot's last store. -/
theorem headerNoChild_step_of_run {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : HeaderNoChild h s)
    (bootIngress : ∀ i, d = .run i → Control.selected s → s.RIP.toNat = 0x400b56 → outstandingChild h = none)
    (step : Engine.step P s d = .next u es) : HeaderNoChild (h ++ [⟨s,d,u,es⟩]) u := by
  intro ctx visible member
  let e : Edge := ⟨s,d,u,es⟩
  have keep {pc} (atSource : parentAt s pc) : outstandingChild (h ++ [e]) = outstandingChild h :=
    outstanding_visible_suffix (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ⟨_,atSource⟩)
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Session ProvableZdr.Gate.Proof.Extra.header_route)
      inv mi machines past step visible member with ⟨_,prior⟩ | ⟨i,run,sel,pred⟩
  · exact (keep ⟨ctx,prior,rfl⟩).trans (old ctx prior member)
  · have here := Control.activeContext sel.1 sel.2
    apply (keep ⟨_,here,rfl⟩).trans
    have casesPred : ∀ p ∈ headerPcs, ∀ a ∈ (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Session
        ProvableZdr.Gate.Proof.Extra.headerPreds) p, a = 0x400b56 ∨ a = ReleasePC.recordBack ∨ a ∈ headerPcs := by
      decide
    rcases casesPred _ member _ pred with initial | back | inside
    · exact bootIngress i run sel initial
    · exact recordBack_noChild inv sel back
    · exact old _ here inside

theorem headerNoChild_step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : HeaderNoChild h s)
    (bootIngress : Control.selected s → s.RIP.toNat = 0x400b56 → outstandingChild h = none)
    (step : Engine.step P s d = .next u es) : HeaderNoChild (h ++ [⟨s,d,u,es⟩]) u :=
  headerNoChild_step_of_run inv mi machines past old (fun _ _ => bootIngress) step

end ProvableZdr.Gate.Proof.Extra.ChildTrack
