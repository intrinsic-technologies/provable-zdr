import ProvableZdr.Gate.Contracts.Attempt.Derive
import ProvableZdr.Gate.Proof.Composition

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Attempt

/-- At any cut of a boot trace, the process provenance premises use the
state after the accepted edges up to that cut. -/
theorem reached_of_bootPrefix {m h last} (path : BootPrefix m h last) : Reached m h last := by
  obtain ⟨b,start,ds,n,ok,load,rfl,rfl⟩ := path
  suffices walk : ∀ (ds : List Decision) {past s} (n : Nat), Reached m past s →
      Reached m (past ++ (trace s ds).edges.take n) (stateAfter s ((trace s ds).edges.take n)) from
    walk ds n (.boot ok load)
  intro xs
  induction xs with
  | nil => intros; simpa [trace,stateAfter] using ‹Reached m _ _›
  | cons d tail ih =>
    intro past s n prev
    cases n with
    | zero => simpa [stateAfter] using prev
    | succ n =>
      cases step : Engine.step P s d with
      | next u es =>
        simpa only [trace,step,List.take_succ_cons,stateAfter_cons,List.append_assoc,List.singleton_append] using
          ih n (prev.snoc step)
      | reject | gap _ | brokenInvariant _ => simpa [trace,step,stateAfter] using prev

/-- A forward protocol step and its machine field give both witnesses at
the exact state specified by an exit, signal or child-outcome premise. -/
theorem Reached.jointFields {m : Model} {field : KernelState → Prop}
    (bootInv : ∀ {b s}, BootOk m gateElf b → sBoot m gateElf b = some s → Invariant m [] s {})
    (bootField : ∀ {b s}, BootOk m gateElf b → sBoot m gateElf b = some s → field s)
    (preserves : ∀ h s w, Invariant m h s w → field s → ∀ d, Post m h s w d)
    (advance : ∀ {h s w d u es}, Invariant m h s w → field s → Engine.step P s d = .next u es → field u)
    {h s} (reach : Reached m h s) : ∃ w, Invariant m h s w ∧ field s := by
  induction reach with
  | boot ok loaded => exact ⟨{},bootInv ok loaded,bootField ok loaded⟩
  | @snoc h s d u es prev step ih =>
    obtain ⟨w,inv,fieldAt⟩ := ih
    have post := preserves h s w inv fieldAt d
    unfold Post at post
    rw [step] at post
    obtain ⟨v,effect⟩ := post
    exact ⟨v,inv.extend step effect,advance inv fieldAt step⟩

end ProvableZdr.Gate.Proof
