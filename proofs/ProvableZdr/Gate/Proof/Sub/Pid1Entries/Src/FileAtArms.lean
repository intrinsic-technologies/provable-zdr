import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.ArmInputs
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkFail

/-! # The arms' inputs of the model file at the record point, proved at the source

Proofs of the statements of `Src/ArmInputs.lean`
from the source facts at the state they read, instead of from the global walk premises:

* `scrubKeepsSrc_proved`: the record scrub's stores, by the scrub's register bounds at the
  source (`Scrub.inv_ofS`) and the stores' footprints (`Scrub.stores_ok`);
* `weightsTailKeepsSrc_proved`: the WEIGHTS tail's stores, by main's body wipe bounds at the
  source and the stores' footprints (`Tail`);
* `weightsArrivalSrc_proved`: the walk's clause at `0x400da8` (`walk_src`);
* `failArrivalSrc_proved`, `failNoChildSrc_proved`: the walk's clause at the five read-site jumps
  to the fail entry (`walk_src`, `failArrival_on`, `failNoChild_on`).

The bounds on `r14` (`ScrubLength`, `BodyLength`) and the `gate_phase` stores
(`PhaseStoresKeep`) stay hypotheses, stated at a state with source facts.

This file imports no `FileAt*` skeleton module: the source-local assembly imports it. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.Tail
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov Sub.Kept

/-! ### Main's body wipe at a source state (as `Scrub.inv_ofS`, `ScrubWipeSrc.lean`) -/

private def mapRows {α β : Type} (f : α → β) (rows : List (Nat × α)) : List (Nat × β) :=
  rows.map fun row => (row.1, f row.2)

private theorem lookup_mapRows {α β : Type} (f : α → β) (rows : List (Nat × α)) (pc : Nat) :
    (mapRows f rows).lookup pc = (rows.lookup pc).map f := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨a, value⟩ := row
    simp only [mapRows, List.map_cons, List.lookup_cons]
    split <;> first | rfl | exact ih

private def regClause (r : RegShape) (v : PhaseLoops.Vals) : Prop :=
  RegFact r (v .rcx) (v .rdx) (v .r14)

private def loopShape : Shape → PhaseLoops.Shape RegShape
  | .reg r => .reg r
  | .jcc cc t f => .jcc cc t f

private theorem loopClause (pc : Nat) (ctx : Ctx) :
    PhaseLoops.Clause regClause (mapRows loopShape shapeTable) pc ctx = Clause pc ctx := by
  unfold PhaseLoops.Clause Clause
  rw [lookup_mapRows]
  cases shapeTable.lookup pc with
  | none => rfl
  | some sh =>
    cases sh with
    | reg r => rfl
    | jcc cc t f => cases t <;> cases f <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- The body wipe's register bounds from the current state's archive and the length at the
wipe's first instruction. -/
theorem inv_ofS
    (len : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      s.RIP = 0x400dca → (s.regValue .r14).toNat ≤ 0x100010)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Inv s := by
  intro ctx vis
  rw [← loopClause]
  refine PhaseLoops.inv_ofS (mapRows loopShape shapeTable) srcNat ?_ ?_ ?_ ?_ inv src ctx vis
  · intro a member h s w i u es source sf _ active step pc c
    rw [loopClause] at c ⊢
    apply allStepsAt member source active step pc c
    rintro rfl
    exact len source sf active (BitVec.eq_of_toNat_eq pc)
  all_goals decide +kernel

end ProvableZdr.Gate.Proof.Pid1Entries.Tail

namespace ProvableZdr.Gate.Proof.Pid1Entries.FileAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup
open Contracts.Wire

/-! ### Hypotheses at a state with source facts -/

/-- `Scrub.ScrubLength` at a state with source facts: at the record scrub's body wipe `r14`
holds a checked frame length. -/
def ScrubLengthSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x4010ef → (s.regValue .r14).toNat ≤ 0x100010

/-- `Tail.BodyLength` at a state with source facts: at main's body wipe `r14` holds a checked
frame length. -/
def BodyLengthSrc : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = 0x400dca → (s.regValue .r14).toNat ≤ 0x100010

/-- `Tail.PhaseStoresKeep` at a state with source facts. -/
def PhaseStoresKeepSrc : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    siteAt h s = .weights → s.RIP.toNat ∈ Tail.phaseStores →
    Engine.step P s (.run i) = .next u es →
    ∀ a, 0x5510dc ≤ a → a < 0x5510e0 → Control.gateByte u a = Control.gateByte s a

/-! ### The arms -/

/-- The record scrub's stores keep the chunk index, the descriptor and the state byte: the
scrub's register bounds at the source come from the source facts and the length at the body
wipe. -/
theorem scrubKeepsSrc_proved (len : ScrubLengthSrc) : ScrubKeepsSrc := by
  intro h s w i u es inv src active mem step
  exact Scrub.stores_ok _ mem inv active rfl
    (Scrub.inv_ofS len inv src _ (Control.activeContext active.1 active.2)) step

/-- The WEIGHTS tail's stores keep the model descriptor: the `gate_phase` stores by hypothesis,
the REP STOS stores by their fixed regions, and main's body wipe by its register bounds at the
source. -/
theorem weightsTailKeepsSrc_proved (len : BodyLengthSrc) (phase : PhaseStoresKeepSrc) :
    WeightsTailKeepsSrc := by
  intro h s w i u es inv src active site mem step
  have split : s.RIP.toNat ∈ Tail.phaseStores ∨ s.RIP.toNat ∈ Tail.repStores ∨
      s.RIP.toNat ∈ Tail.wipeStores := by
    simp only [Tail.weightsTailStores, Tail.phaseStores, Tail.repStores, Tail.wipeStores,
      List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    omega
  rcases split with ph | rep | wipe
  · exact phase inv src active site ph step
  · exact Tail.rep_ok _ rep inv active rfl step
  · exact Tail.wipe_okC _ wipe inv active rfl
      (Tail.inv_ofS len inv src _ (Control.activeContext active.1 active.2)) step

/-- A WEIGHTS frame arrives at `0x400da8` in state 2: the walk's clause there, from the walk at
the source. -/
theorem weightsArrivalSrc_proved : WeightsArrivalSrc := by
  intro h s w inv src active pc
  have vis := (walk_src inv src).live active
  have at_ : s.RIP.toNat = 0x400da8 := by rw [pc]; rfl
  rw [at_] at vis
  unfold Vis at vis
  rw [show locTable.lookup 0x400da8 = some .weights from by decide] at vis
  exact vis.1.live

/-- A read-site jump to the fail entry arrives after a record-point visit with an accepted
length in `r14`: the walk and the machine invariant at the jump's source. -/
theorem failArrivalSrc_proved : FailArrivalSrc :=
  fun inv src active step _ site =>
    failArrival_on inv (walk_src inv src) src.machine active step site

/-- No child is outstanding when the read site jumps to the fail entry: the walk's trail and the
machine invariant at the jump's source. -/
theorem failNoChildSrc_proved : FailNoChildSrc :=
  fun inv src active step _ site =>
    failNoChild_on inv (walk_src inv src) src.machine active step site

end ProvableZdr.Gate.Proof.Pid1Entries.FileAt
