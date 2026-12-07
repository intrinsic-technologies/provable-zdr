import ProvableZdr.Gate.Proof.Invariant

/-!
# One induction over the actual boot history

The shared eliminators of the history-indexed state record (`docs/gate/design/quiet-session.md`,
"A single preservation induction"). `A h s` is a fact about the state `s` reached by the history
`h`; the instance is `MachineInv s ∧ InvariantExtra h s` (`Machine/Invariant.lean`).

* `StepAt A h e`: the local machine step of one edge, for every source cursor.
* `Advance A h e`: the same together with the protocol effect of the edge at that cursor.
* `EarlierAt A h` / `Earlier A h`: the archive of exactly the edges already executed in `h`.
  A request for an archived edge must exhibit a strict split `h = pre ++ x :: tail`.

`historyOfInvariant` runs the induction along an invariant's own archived prefixes, so it needs
only the machine-side step: the protocol invariants of the prefixes are the archive's. It is the
eliminator below the release proof (`machine_transfers`, `reached_machineInv`).
`jointHistory` runs it along a bare `Reached` witness and constructs the protocol invariants on
the way, so its local step also supplies the edge's `Effect`. It is the eliminator above the
release proof (faithful reachability suppliers, `Procs.ForkSiteClear`).

Neither eliminator takes a global supplier: the local step only sees the source tuple and the
completed earlier edges. Everything here is sorry-free.
-/

namespace ProvableZdr.Gate.Proof.History
open Spec Spec.Gate LinuxUser

/-- The machine-side local step of one edge, for every cursor satisfying the source invariant. -/
def StepAt (A : List Edge → KernelState → Prop) (h : List Edge) (e : Edge) : Prop :=
  ∀ {w}, Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events → A (h ++ [e]) e.after

/-- A local step works for every cursor satisfying the source invariant, and also supplies the
edge's protocol effect at that cursor. -/
def Advance (A : List Edge → KernelState → Prop) (h : List Edge) (e : Edge) : Prop :=
  ∀ {w}, Invariant installed h e.before w →
    Engine.step P e.before e.decision = .next e.after e.events →
    A (h ++ [e]) e.after ∧ ∃ v, Effect installed h w e v

/-- Machine-side archive: only steps already executed can be queried. -/
def EarlierAt (A : List Edge → KernelState → Prop) (h : List Edge) : Prop :=
  ∀ {pre x tail}, h = pre ++ x :: tail → A pre x.before ∧ StepAt A pre x

/-- Archive with the protocol effects of the executed steps. -/
def Earlier (A : List Edge → KernelState → Prop) (h : List Edge) : Prop :=
  ∀ {pre x tail}, h = pre ++ x :: tail → A pre x.before ∧ Advance A pre x

theorem Advance.stepAt {A h e} (adv : Advance A h e) : StepAt A h e :=
  fun inv step => (adv inv step).1

theorem Earlier.toAt {A h} (past : Earlier A h) : EarlierAt A h := by
  intro pre x tail split
  obtain ⟨held, adv⟩ := past split
  exact ⟨held, adv.stepAt⟩

theorem EarlierAt.nil {A} : EarlierAt A [] := by
  intro pre x tail split
  cases pre <;> cases split

theorem Earlier.nil {A} : Earlier A [] := by
  intro pre x tail split
  cases pre <;> cases split

/-- Append the current edge to the archive. -/
theorem EarlierAt.snoc {A h e} (past : EarlierAt A h) (held : A h e.before) (here : StepAt A h e) :
    EarlierAt A (h ++ [e]) := by
  intro pre x tail split
  rcases List.eq_nil_or_concat tail with rfl | ⟨rest, last, rfl⟩
  · obtain ⟨rfl, eq⟩ := List.append_inj' split rfl
    cases eq
    exact ⟨held, here⟩
  · have eq : h ++ [e] = (pre ++ x :: rest) ++ [last] := by
      simpa [List.append_assoc] using split
    obtain ⟨strict, _⟩ := List.append_inj' eq rfl
    exact past strict

theorem Earlier.snoc {A h e} (past : Earlier A h) (held : A h e.before) (here : Advance A h e) :
    Earlier A (h ++ [e]) := by
  intro pre x tail split
  rcases List.eq_nil_or_concat tail with rfl | ⟨rest, last, rfl⟩
  · obtain ⟨rfl, eq⟩ := List.append_inj' split rfl
    cases eq
    exact ⟨held, here⟩
  · have eq : h ++ [e] = (pre ++ x :: rest) ++ [last] := by
      simpa [List.append_assoc] using split
    obtain ⟨strict, _⟩ := List.append_inj' eq rfl
    exact past strict

/-- The archived states of the history, as a membership statement. -/
theorem EarlierAt.mem {A h} (past : EarlierAt A h) {x} (member : x ∈ h) :
    ∃ pre, A pre x.before := by
  obtain ⟨pre, tail, split⟩ := List.append_of_mem member
  exact ⟨pre, (past split).1⟩

/-- The induction along an invariant's archived prefixes. Each local step receives the source
invariant, `A` at the source and the archive of the strictly earlier edges. -/
theorem historyOfInvariant {A : List Edge → KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s → A [] s)
    (localStep : ∀ {h e}, A h (Edge.before e) → EarlierAt A h → StepAt A h e)
    {h s w} (inv : Invariant installed h s w) : A h s ∧ EarlierAt A h := by
  suffices ∀ {g s}, Reached installed g s → ∀ {cursor}, Invariant installed g s cursor →
      A g s ∧ EarlierAt A g from this inv.reached inv
  intro g s reach
  induction reach with
  | boot ok loaded => intros; exact ⟨boot ok loaded, EarlierAt.nil⟩
  | @snoc pre state d u es _ accepted previous =>
    intro cursor archive
    let e : Edge := ⟨state, d, u, es⟩
    obtain ⟨prior, snapshot⟩ := archive.prefix pre.length e (by simp [e])
    have source : Invariant installed pre state prior := by simpa [e] using snapshot
    obtain ⟨held, past⟩ := previous source
    have here : StepAt A pre e := fun i st => localStep (e := e) held past i st
    exact ⟨here source accepted, past.snoc held here⟩

/-- One induction on a reached history supplies the protocol cursor, the history-indexed state
facts, and certificates for exactly the earlier edges of this execution. -/
theorem jointHistory {A : List Edge → KernelState → Prop}
    (boot : ∀ {b s}, BootOk installed gateElf b → sBoot installed gateElf b = some s →
      Invariant installed [] s {} ∧ A [] s)
    (localStep : ∀ {h e}, A h (Edge.before e) → Earlier A h → Advance A h e)
    {h s} (reach : Reached installed h s) :
    (∃ w, Invariant installed h s w) ∧ A h s ∧ Earlier A h := by
  induction reach with
  | boot ok loaded =>
    obtain ⟨inv, aux⟩ := boot ok loaded
    exact ⟨⟨{}, inv⟩, aux, Earlier.nil⟩
  | @snoc h s d u es _ st ih =>
    let e := Edge.mk s d u es
    obtain ⟨⟨w, inv⟩, aux, past⟩ := ih
    have here : Advance A h e := fun i accepted => localStep (e := e) aux past i accepted
    obtain ⟨next, v, eff⟩ := here inv st
    exact ⟨⟨v, inv.extend st eff⟩, next, past.snoc aux here⟩

end ProvableZdr.Gate.Proof.History
