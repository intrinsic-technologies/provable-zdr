import ProvableZdr.Gate.Proof.Machine.Quiet.RestAttempt
import ProvableZdr.Gate.Proof.Sub.ReadParts.ProtocolAttempts

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem finished_of_inactive {h s w j q} (inv : Invariant installed h s w)
    (row : (monAt installed h).attempts[j]? = some q)
    (inactive : (monAt installed h).active ≠ some j) :
    ∃ f, q.finishAt = some f ∧ f < h.length := by
  have windows := ReadParts.strictWindow_of_invariant inv
  cases fin : q.finishAt with
  | none => exact (inactive ((windows.win.open_iff j q row).mp fin)).elim
  | some f => exact ⟨f, rfl, (windows.lt j q row).2 f fin⟩

/-- Between attempts a quiet decision preserves all four attempt fields. Every recorded
window finished before this edge, and the quiet monitor keeps the attempt array. -/
theorem attempts_no_active {h s w d u es} (inv : Invariant installed h s w)
    (quiet : NoEmission h s d u es) (idle : (monAt installed h).active = none) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  apply ReadParts.attempts_of_finished inv.endpoint.refined.attempts
  · intro j q row
    exact finished_of_inactive inv row (by simp [idle])
  · left
    rw [quiet.2.2.2.2]

/-- On a peer decision only the active attempt's live child can require a new drain proof.
All earlier windows keep their original projections, reads, and before-wait histories. -/
theorem live_drains_of_active {h s w} {e : Edge} (inv : Invariant installed h s w)
    (activeDrains : ∀ (j : Nat) q child, (monAt installed h).active = some j →
      (monAt installed h).attempts[j]? = some q → q.child = some child →
      (e.before.external.task? child).isSome = true → AttemptDrains (history (h ++ [e])) q) :
    LiveDrains h e := by
  intro j q child row childEq live
  by_cases active : (monAt installed h).active = some j
  · exact activeDrains j q child active row childEq live
  obtain ⟨_, fin, lt⟩ := finished_of_inactive inv row active
  have same := ReadParts.attemptEdges_snoc_finished (e := e) fin lt
  have old := inv.endpoint.refined.attempts
  constructor
  · intro run proj
    obtain ⟨reader, drain⟩ := old.drain j q row run (by simpa only [childProjection, same] using proj)
    refine ⟨reader, ⟨⟨by simpa only [same] using drain.origin.birth⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [same] using drain.resumedRead
    · simpa only [drainReads, same] using drain.readsAfterWait
    · simpa only [drainReads, same] using drain.chain
    · simpa only [drainReads, same] using drain.output
    · simpa only [drainReads, same] using drain.eof
  · intro drained run proj
    obtain ⟨reader, origin, before⟩ := old.beforeWaitDrained j q row drained run
      (by simpa only [childProjection, same] using proj)
    exact ⟨reader, ⟨by simpa only [same] using origin.birth⟩,
      by simpa only [beforeChild, same] using before⟩

end ProvableZdr.Gate.Proof.QuietRest
