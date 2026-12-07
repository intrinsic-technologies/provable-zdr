import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkOther
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkArrive

/-! # The read-section walk at every reached state

`Walk` holds at boot (PID 1 is selected at `0x400000`, outside the read section, with nothing
saved) and is kept by every edge: a selected PID-1 instruction (`RunStep`, the walk's data
layer) or any other edge (`Walk.other`). So it holds wherever the invariant does, and the walk's
deliveries (`WalkGoal`) follow from `RunStep` alone. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census
open Contracts.Wire

/-- One selected PID-1 instruction keeps the walk. -/
def RunStep : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s →
    Engine.step P s (.run i) = .next u es → Walk h s → Walk (h ++ [⟨s, .run i, u, es⟩]) u

/-- The walk at boot. -/
theorem Walk.boot {b s} (loaded : sBoot installed gateElf b = some s) : Walk [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  have at_ : ∀ ctx, Control.scrubContext s = some ctx → ctx.RIP.toNat = 0x400000 := by
    intro ctx vis
    rw [Control.activeContext sel.1 sel.2] at vis
    cases Option.some.inj vis
    change s.RIP.toNat = 0x400000
    rw [bm.entry]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx vis
    rw [at_ ctx vis]
    exact Vis.off (by decide) _ _ _
  · intro ctx vis wrap
    rw [at_ ctx vis] at wrap
    exact absurd wrap (by decide)
  · intro ctx vis wrap
    rw [at_ ctx vis] at wrap
    exact absurd wrap (by decide)
  · intro task entry found carries
    exact (Sub.Pid1Stack.noCarries_of_selected sel found carries).elim

/-- The walk at every reached state, from its data layer. -/
theorem walk_of_run (p : Premises) (idle : IdleFrame) (read : ReadEdge) (run : RunStep)
    {h s w} (inv : Invariant installed h s w) : Walk h s := by
  refine (History.historyOfInvariant (A := Walk) (fun _ loaded => Walk.boot loaded) ?_ inv).1
  intro h e held _ w source step
  obtain ⟨s, d, u, es⟩ := e
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, active⟩ := own
    exact run source active step held
  · exact Walk.other p idle read source step (fun i eq sel => own ⟨i, eq, sel⟩) held

/-- The walk's deliveries, from its data layer. -/
theorem walkGoal_of_run (p : Premises) (run : RunStep) : WalkGoal :=
  walkGoal_of_walk fun idle read _ _ _ inv => walk_of_run p idle read run inv

end ProvableZdr.Gate.Proof.Pid1Entries
