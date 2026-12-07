import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Machine.Extra

/-! # The engine's parts from the source facts

`Row.holds_src`: the engine's conclusion from the source facts of the current state, without
`Invariant.sourceFacts`. `Parts h s` comes from `SourceFacts h s`, and `Parts` at every earlier
edge from its archive `src.past` (`src_prefix`). So a row proved this way can supply a fact that
the history induction itself consumes (an `InvariantExtra` step or a leaf it calls), which
`Row.holds` (`OfInv.lean`, through `Invariant.sourceFacts`) cannot. This file sits below
`Machine/Invariant.lean`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine

namespace Sub.Kept

/-- The invariant at the source of an earlier edge. -/
theorem inv_split {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

/-- The source facts at the source of an earlier edge. -/
theorem src_prefix {h s pre e tail} (src : SourceFacts h s) (cut : h = pre ++ e :: tail) :
    SourceFacts pre e.before := by
  obtain ⟨⟨mi, extra⟩, _⟩ := src.past cut
  exact ⟨mi, extra, fun {p x xs} eq =>
    src.past (pre := p) (tail := xs ++ e :: tail) (by simp [cut, eq])⟩

/-- The engine's parts from the source facts. -/
theorem parts_of_src {h s} (src : SourceFacts h s) : Parts h s :=
  ⟨src.machine, src.extra.prefixData src.machine, src.extra.noKvmDevice, src.extra.liveFrames,
    src.extra.stack, src.extra.stop, src.extra.pid1Frames, src.extra.pid1Frames.2.2.2.2, src.extra.pid1Calls⟩

/-- The engine's parts at the source of every earlier edge. -/
theorem past_of_src {h s} (src : SourceFacts h s) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before :=
  fun split => parts_of_src (src_prefix src split)

/-- A closed row with its by-hand stores, call buffers and dead spans holds at a state with
source facts. -/
theorem Row.holds_src (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (calls : ∀ p ∈ r.live, CallMisses r p)
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_of_parts r closed hand calls never inv (parts_of_src src) (past_of_src src)

/-- `Row.holds_src` with `CallMissesP`. -/
theorem Row.holds_srcP (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc)
    (calls : ∀ p ∈ r.live, CallMissesP r p)
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_of_partsP r closed hand calls never inv (parts_of_src src) (past_of_src src)

/-- A closed row that keeps registers only holds at a state with source facts. -/
theorem Row.holds_regs_src (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeeps r pc) (noBytes : r.bytes = [])
    (never : ∀ p ∈ r.dead, Never p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_of_regs r closed hand noBytes never inv (parts_of_src src) (past_of_src src)

/-! ## Rows whose `byHand` stores and dead spans see the source facts -/

/-- A dead span never visited at a state with source facts. -/
abbrev NeverSrc (p : Span) : Prop := NeverOn (fun h s => SourceFacts h s) p

/-- A `byHand` store that keeps the row's bytes at a state with source facts. -/
abbrev OwnStepKeepsSrc (r : Row) (pc : Nat) : Prop := OwnStepKeepsOn (fun h s => SourceFacts h s) r pc

/-- `Row.holds_srcN` with `CallMissesP`. -/
theorem Row.holds_srcNP (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeepsSrc r pc)
    (calls : ∀ p ∈ r.live, CallMissesP r p)
    (never : ∀ p ∈ r.dead, NeverSrc p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_of_partsOn r (fun src split => src_prefix src split) closed hand calls never src inv
    (parts_of_src src) (past_of_src src)

/-- `Row.holds_srcN` for a row that keeps registers only. -/
theorem Row.holds_regs_srcN (r : Row) (closed : r.closed = true)
    (hand : ∀ pc ∈ r.byHand, OwnStepKeepsSrc r pc) (noBytes : r.bytes = [])
    (never : ∀ p ∈ r.dead, NeverSrc p)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : r.Holds h s :=
  Row.holds_of_regsOn r (fun src split => src_prefix src split) closed hand noBytes never src inv
    (parts_of_src src) (past_of_src src)

end Sub.Kept
end ProvableZdr.Gate.Proof
