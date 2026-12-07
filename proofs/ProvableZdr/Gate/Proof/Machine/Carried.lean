import ProvableZdr.Gate.Proof.Machine.Extra

/-!
# Carried facts

A fact `X h s` with a boot case and a step that reads only the source of one edge holds at the
source of every edge of the single history induction. `SourceFacts.carried` gives it from the
source invariant and `SourceFacts` (the source `MachineInv`, `InvariantExtra` and the archive of
the earlier sources), so it can be called inside `Held.step`, before the target facts exist, and
after the induction from `inv.sourceFacts`. Such a fact needs no record field.

The step of a carried fact may read every record field at the source and other carried facts at
the source. A fact consumed inside `MachineInv.step_local` must not use `step_local` in its own
step.

* `SourceFacts.carried`: the step reads the source invariant and `SourceFacts`.
* `SourceFacts.carriedState`: a state fact whose step reads the source `MachineInv` alone.
* `SourceFacts.carriedEdges`: the step also reads the archived `EdgeFacts` of its edge.
* `SourceFacts.last`, `SourceFacts.earlier`: the source tuple at an earlier edge.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- The archive of a prefix is part of the archive of the history. -/
theorem History.EarlierAt.prefix {A : List Edge → KernelState → Prop} {pre : List Edge} {e : Edge}
    (past : History.EarlierAt A (pre ++ [e])) : History.EarlierAt A pre := by
  intro p x tail split
  exact past (pre := p) (x := x) (tail := tail ++ [e]) (by rw [split]; simp)

/-- The source tuple of the last edge of a history. -/
theorem SourceFacts.last {pre : List Edge} {e : Edge} {s : KernelState}
    (src : SourceFacts (pre ++ [e]) s) : SourceFacts pre e.before :=
  have held := (src.past (pre := pre) (x := e) (tail := []) rfl).1
  ⟨held.1, held.2, History.EarlierAt.prefix src.past⟩

/-- The source tuple at any earlier edge of a history. -/
theorem SourceFacts.earlier {h pre : List Edge} {x : Edge} {tail : List Edge} {s : KernelState}
    (src : SourceFacts h s) (split : h = pre ++ x :: tail) : SourceFacts pre x.before := by
  refine ⟨(src.past split).1.1, (src.past split).1.2, ?_⟩
  intro p y rest cut
  exact src.past (pre := p) (x := y) (tail := rest ++ x :: tail) (by rw [split, cut]; simp)

/-- A fact with a source-local step, at the source of the current edge. -/
theorem SourceFacts.carried {X : List Edge → KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s → X [] s)
    (step : ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s → X h s →
      Engine.step P s d = .next u es → X (h ++ [⟨s, d, u, es⟩]) u)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : X h s := by
  suffices ∀ {g t}, Reached installed g t → ∀ {v}, Invariant installed g t v → SourceFacts g t →
      X g t from this inv.reached inv src
  intro g t reach
  induction reach with
  | boot ok loaded => intros; exact boot ok loaded
  | @snoc pre state d u es _ accepted previous =>
    intro v archive facts
    let e : Edge := ⟨state, d, u, es⟩
    obtain ⟨prior, snapshot⟩ := archive.prefix pre.length e (by simp [e])
    have source : Invariant installed pre state prior := by simpa [e] using snapshot
    have earlier : SourceFacts pre state := SourceFacts.last (e := e) facts
    exact step source earlier (previous source earlier) accepted

/-- The state-only case: the step reads the source `MachineInv` alone. -/
theorem SourceFacts.carriedState {X : KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s → X s)
    (step : ∀ {s d u es}, MachineInv s → X s → Engine.step P s d = .next u es → X u)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : X s :=
  SourceFacts.carried (X := fun _ s => X s) boot
    (fun _ facts old accepted => step facts.machine old accepted) inv src

/-- The same carrier when the step also reads the archived `EdgeFacts` of its edge (for example
its `permitted` clause). -/
theorem SourceFacts.carriedEdges {X : List Edge → KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s → X [] s)
    (step : ∀ {h s w d u es}, Invariant installed h s w → SourceFacts h s → X h s →
      Engine.step P s d = .next u es → EdgeFacts installed ⟨s, d, u, es⟩ →
      X (h ++ [⟨s, d, u, es⟩]) u)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : X h s := by
  suffices ∀ {g t}, Reached installed g t → ∀ {v}, Invariant installed g t v → SourceFacts g t →
      X g t from this inv.reached inv src
  intro g t reach
  induction reach with
  | boot ok loaded => intros; exact boot ok loaded
  | @snoc pre state d u es _ accepted previous =>
    intro v archive facts
    let e : Edge := ⟨state, d, u, es⟩
    obtain ⟨prior, snapshot⟩ := archive.prefix pre.length e (by simp [e])
    have source : Invariant installed pre state prior := by simpa [e] using snapshot
    have earlier : SourceFacts pre state := SourceFacts.last (e := e) facts
    exact step source earlier (previous source earlier) accepted (archive.edges e (by simp [e]))

end ProvableZdr.Gate.Proof
