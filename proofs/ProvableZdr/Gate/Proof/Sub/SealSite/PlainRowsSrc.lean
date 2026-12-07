import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Machine.Cut.Start
import ProvableZdr.Gate.Contracts.Boot.Fetch

/-! # The reply plaintext rows on the source facts

`PlainRows.lean` takes `Receive.ReachedMachineInv` and its rows' `Holds` at every reached state.
A step lemma of the history induction (the REP write's `rep_window`) has only the source facts of
its own history. The lemmas here are the same with each premise asked at a state with source
facts: the machine invariant is `src.machine`, and the source facts at the anchor step and at each
later edge come from `src_prefix`. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUser.Machine
open ProvableZdr.Gate.Proof.Sub.Kept

private theorem last_state_src {h s} (r : Reached installed h s) (nonempty : h ≠ []) :
    h.getLast?.map Edge.after = some s := by
  cases r with
  | boot => exact (nonempty rfl).elim
  | snoc => simp

/-- The source facts at an endpoint of a prefix away from the ELF entry: a nonempty history has
one endpoint, and the archive holds the source facts at the source of each later edge. -/
theorem prefix_src {H s w} (inv : Invariant installed H s w) (src : SourceFacts H s)
    {h rest : List Edge} {t v} (split : H = h ++ rest) (other : Invariant installed h t v)
    (away : t.RIP.toNat ≠ 0x400000) : SourceFacts h t := by
  have nonempty : h ≠ [] := by
    rintro rfl
    obtain ⟨_, _, loaded⟩ := Cut.reached_nil other.reached
    have entry := (boot_machine (img := Img.image) rfl loaded).entry
    revert away
    rw [entry]
    decide
  cases rest with
  | nil =>
    rw [List.append_nil] at split
    subst split
    have eq := Option.some.inj
      ((last_state_src inv.reached nonempty).symm.trans (last_state_src other.reached nonempty))
    exact eq ▸ src
  | cons x tail =>
    obtain ⟨⟨mi, extra⟩, _⟩ := src.past split
    obtain ⟨c, before⟩ := inv.prefix h.length x (by simp [split])
    have prior : Invariant installed h x.before c := by rw [split] at before; simpa using before
    have same := Option.some.inj ((last_state_src prior.reached nonempty).symm.trans
      (last_state_src other.reached nonempty))
    subst same
    refine ⟨mi, extra, ?_⟩
    intro pre y tl cut
    exact src.past (pre := pre) (x := y) (tail := tl ++ x :: tail) (by rw [split, cut]; simp)

/-- `RowHolds` at a state with source facts. -/
def RowHoldsAt (r : Row) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w → SourceFacts h s →
    r.Holds h s

/-- `Entry` at a state with source facts. -/
def EntryAt (pc : Nat) : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState} {es : List Event},
    Invariant installed h s w → SourceFacts h s → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es → Plain h u

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
