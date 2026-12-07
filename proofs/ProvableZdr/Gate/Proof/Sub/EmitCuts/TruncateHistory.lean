import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncGuardObserve
import ProvableZdr.Gate.Proof.Sub.EmitCuts.PausedOpen

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser Contracts.Attempt Cleanup

theorem monAt_snoc_observe (h : List Edge) (e : Edge) :
    monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
  simp [monAt, monitor, List.foldl_append]

private theorem snoc_ind {α : Type _} {P : List α → Prop}
    (nil : P []) (snoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  have h : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons y ys ih => simpa [List.reverse_cons] using snoc ys.reverse y ih
  simpa using h xs.reverse

theorem truncGuard_monAt (h : List Edge) : TruncGuard.MG (monAt installed h) := by
  refine snoc_ind (P := fun h => TruncGuard.MG (monAt installed h)) ?_ ?_ h
  · exact TruncGuard.mg_empty
  · intro h e ih
    try dsimp only at ih ⊢
    rw [monAt_snoc_observe]
    exact (TruncGuard.Inv.observe (e := e) ih).1

/-- `truncateAttempted` is set only after a truncating `open`. -/
theorem attempted_monAt {h : List Edge} (att : (monAt installed h).truncateAttempted = true) :
    ∃ e ∈ h, TruncGuard.TruncEdge e := by
  revert att
  refine snoc_ind (P := fun h => (monAt installed h).truncateAttempted = true →
    ∃ e ∈ h, TruncGuard.TruncEdge e) ?_ ?_ h
  · intro att
    exact absurd att (by simp [monAt, monitor])
  · intro h e ih att
    try dsimp only at ih att ⊢
    rw [monAt_snoc_observe] at att
    rcases (TruncGuard.Inv.observe (e := e) (truncGuard_monAt h)).2 with same | ⟨edge, _⟩
    · obtain ⟨x, mem, hx⟩ := ih (by rw [← same]; exact att)
      exact ⟨x, List.mem_append_left _ mem, hx⟩
    · exact ⟨e, by simp, edge⟩

/-- With no truncating `open` in the history, the monitor is not in a truncation-result phase. -/
theorem fresh_phase {h : List Edge} (fresh : ∀ e ∈ h, ¬ TruncGuard.TruncEdge e) :
    (monAt installed h).session.phase ≠ .retryTruncate ∧ (monAt installed h).session.phase ≠ .paused := by
  have g := (truncGuard_monAt h).2
  have noAtt : (monAt installed h).truncateAttempted ≠ true := fun att => by
    obtain ⟨e, mem, te⟩ := attempted_monAt att
    exact fresh e mem te
  constructor
  · intro hp
    exact noAtt (g (by rw [hp] <;> rfl))
  · intro hp
    exact noAtt (g (by rw [hp] <;> rfl))

/-- Even when the model is opened after the monitor pauses, its observation stays quiet. -/
theorem open_not_paused {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s) (target : MachineInv u)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 2) :
    (monAt installed h).session.phase ≠ .paused := by
  obtain ⟨a,rfl⟩ := C1.openReply inv mi target site step emit issued nr
  obtain ⟨ptr,flags,mode⟩ := Pid1OpenSites.Launch.openCallArgs_of
    (fun inv => Kept.parts_of_src inv.sourceFacts) (fun inv => inv.sourceFacts) inv mi target site step emit issued nr
  intro paused
  have attempted := (truncGuard_monAt h).2 (by rw [paused]; rfl)
  exact CleanupReturn.paused_open_quiet inv inv.sourceFacts step issued.observed issued.parent nr ptr flags mode paused attempted emit

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
