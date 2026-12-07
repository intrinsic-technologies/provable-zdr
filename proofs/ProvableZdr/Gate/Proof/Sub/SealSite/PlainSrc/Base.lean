import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRowsSrc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

/-! # An invariant state with its source facts

`InvSrc h s w` is `Invariant installed h s w` together with `SourceFacts h s`. A step lemma of the
history induction has both at its own state, and at every prefix: `InvSrc.prefix` is
`Invariant.prefix` with the source facts from `Kept.src_prefix`.

The modules under `SealSite/PlainSrc/` are copies of the `SealSite/Plain*` modules (the reply
plaintext route) with `Invariant installed` replaced by `InvSrc`, in the namespace
`SealSite.Plain.Src`. A premise of the form `∀ {h s w}, Invariant installed h s w → X` becomes
`∀ {h s w}, InvSrc h s w → X`, which a step lemma can discharge from its source facts. Dot
notation on an `InvSrc` finds `InvSrc.prefix` and `InvSrc.sourceFacts` before the parent's
`Invariant.prefix` and `Invariant.sourceFacts` (the latter in `HistoryInduction`, which these
modules must not import), and a `CoeOut` passes an `InvSrc` to the unchanged lemmas that take
`Invariant`.

The premise types that the route takes from modules outside `Plain*` are restated here, in the
mirror namespace, so that their names in the copied code resolve to the `InvSrc` forms. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine

/-- An invariant state with its source facts. -/
structure InvSrc (h : List Edge) (s : KernelState) (w : Cursor) : Prop
    extends Invariant installed h s w where
  src : SourceFacts h s

namespace InvSrc
variable {h : List Edge} {s : KernelState} {w : Cursor}

instance : CoeOut (InvSrc h s w) (Invariant installed h s w) := ⟨InvSrc.toInvariant⟩

/-- The source facts (shadows `Invariant.sourceFacts`). -/
theorem sourceFacts (g : InvSrc h s w) : SourceFacts h s := g.src

/-- The machine invariant at the source of every edge of the history (shadows
`Invariant.prefixMachineInv`). -/
theorem prefixMachineInv (g : InvSrc h s w) : ∀ e ∈ h, MachineInv e.before :=
  g.src.prefixMachine

private theorem split_at {h : List Edge} {n : Nat} {e : Edge} (pos : h[n]? = some e) :
    h = h.take n ++ e :: h.drop (n + 1) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp pos
  conv => lhs; rw [← List.take_append_drop n h]
  rw [List.drop_eq_getElem_cons lt, eq]

/-- `Invariant.prefix` with the source facts at the prefix. -/
theorem «prefix» (g : InvSrc h s w) (n : Nat) (e : Edge) (pos : h[n]? = some e) :
    ∃ prior, InvSrc (h.take n) e.before prior := by
  obtain ⟨prior, inv⟩ := g.toInvariant.prefix n e pos
  exact ⟨prior, inv, Sub.Kept.src_prefix g.src (split_at pos)⟩

end InvSrc

open Lean Elab Tactic Meta in
/-- Close a goal `SourceFacts g t` from the context: by assumption; by `Kept.src_prefix` from an
`InvSrc` (or `SourceFacts`) hypothesis and a split `h = pre ++ e :: tail` (either orientation, or `rfl`);
or by `Plain.prefix_src` from an `InvSrc`, a split `H = g ++ rest` (possibly under `∃ rest`)
and an `Invariant installed g t _` hypothesis, away from the entry point. The mirror's generated fixes
use it where an external structure (`Row.Since`, a walk's step function, …) hands back a bare
`Invariant` at an earlier state of the history. -/
elab "src_at" : tactic => withMainContext do
  let tryTac (t : TacticM Unit) : TacticM Bool := do
    let st ← saveState
    try t; return true
    catch _ => st.restore; return false
  if ← tryTac (evalTactic (← `(tactic| assumption))) then return
  let lctx ← getLCtx
  let mut gs : Array Term := #[]
  let mut srcs : Array Term := #[]
  let mut cuts : Array Term := #[]
  let mut exs : Array Term := #[]
  let mut invs : Array Term := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let id ← Term.exprToSyntax d.toExpr
    if ty.isAppOf ``InvSrc then
      gs := gs.push id; srcs := srcs.push (← `(InvSrc.src $id))
    else if ty.isAppOf ``SourceFacts then srcs := srcs.push id
    else if ty.isAppOf ``Invariant then invs := invs.push id
    else if ty.isEq then cuts := cuts.push id
    else if ty.isAppOf ``Exists then exs := exs.push id
  for sf in srcs do
    if ← tryTac (evalTactic (← `(tactic| exact Sub.Kept.src_prefix $sf rfl))) then return
    for c in cuts do
      if ← tryTac (evalTactic (← `(tactic| exact Sub.Kept.src_prefix $sf $c))) then return
      if ← tryTac (evalTactic (← `(tactic| exact Sub.Kept.src_prefix $sf ($c).symm))) then return
    if ← tryTac (evalTactic (← `(tactic| exact Sub.Kept.src_prefix $sf (by simp)))) then return
  let away ← `(term| by first | omega | (simp only [*] at *; decide) | simp_all | decide)
  for g in gs do
    for o in invs do
      for c in cuts do
        if ← tryTac (evalTactic (← `(tactic|
            exact Sub.SealSite.Plain.prefix_src (InvSrc.toInvariant $g) (InvSrc.src $g) $c $o $away))) then return
      for x in exs do
        if ← tryTac (evalTactic (← `(tactic|
            exact Exists.elim $x fun _ cut => Sub.SealSite.Plain.prefix_src (InvSrc.toInvariant $g)
              (InvSrc.src $g) cut $o $away))) then return
  throwError "src_at: no source facts and history split for the goal"

namespace Sub.SealSite.Plain.Src

/-! ## Premise types from outside `Plain*`, at states with source facts -/

/-- `Receive.ReachedMachineInv` on `InvSrc`. -/
def Receive.ReachedMachineInv : Prop := ∀ {h s w}, InvSrc h s w → MachineInv s

theorem reached_machineInv : Receive.ReachedMachineInv := fun g => g.src.machine

open CallSetup in
/-- `CallSetup.GateTransferCoverage` on `InvSrc`. -/
def GateTransferCoverage : Prop := ∀ {h w} {e : Edge} {target : BitVec 64},
  InvSrc h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
  ¬Control.LiveCrypto h e.before → (∀ id a, e.decision ≠ .network id a) →
  (∀ file answers, e.decision ≠ .trigger file answers) →
  0x400000 < target.toNat → target.toNat < 0x407000 → parentAt e.after target → GateArrival e target

open Pid1OpenSites.Launch in
/-- `Launch.KillPhase` on `InvSrc`: at the kill CALL of the wait loop the session collects. -/
def KillPhase : Prop := ∀ {h s w}, InvSrc h s w → Control.selected s →
  s.RIP = 0x403860 → ∃ keys j r, (monAt installed h).session.phase = .collecting keys j r

open Pid1OpenSites.Launch in
/-- `Launch.WaitSite` on `InvSrc`. -/
def WaitSite : Prop :=
  ∀ {h s w task entry}, InvSrc h s w → SavedCall h s task entry 61 →
    ∃ i q tid, Active h i q ∧ q.child = some tid ∧
      (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
      (Engine.syscallArguments entry.context).arg3 = 0

/-! The qualified spellings used by the copied code. -/
namespace Launch
abbrev KillPhase : Prop := Src.KillPhase
abbrev WaitSite : Prop := Src.WaitSite
end Launch

end Sub.SealSite.Plain.Src
end ProvableZdr.Gate.Proof

section Check
open ProvableZdr.Gate.Proof ProvableZdr.Spec.Gate LinuxUser
/-- The coercion: an `InvSrc` passes where an `Invariant` is expected once the implicits are known. -/
example {h s w} (g : InvSrc h s w) (f : ∀ {h s w}, Invariant installed h s w → h.length = h.length) :
    h.length = h.length := f (s := s) (w := w) g
example {h s w} (g : InvSrc h s w) : ∀ e ∈ h, MachineInv e.before := g.prefixMachineInv
example {h s w h0 e0 rest w0} (g : InvSrc h s w) (cut : h = h0 ++ e0 :: rest)
    (inv0 : Invariant installed h0 e0.before w0) : InvSrc h0 e0.before w0 := ⟨inv0, by src_at⟩
example {h s w h0 e0 rest w0} (g : InvSrc h s w) (cut : h0 ++ e0 :: rest = h)
    (inv0 : Invariant installed h0 e0.before w0) : InvSrc h0 e0.before w0 := ⟨inv0, by src_at⟩
end Check
