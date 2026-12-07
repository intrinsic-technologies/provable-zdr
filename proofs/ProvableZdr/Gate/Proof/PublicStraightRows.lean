import ProvableZdr.Gate.Contracts.Wire.DocumentRegion
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4003f0
import ProvableZdr.Gate.Census.Rows.F405e30
import ProvableZdr.Gate.Census.Rows.F405e40

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire Census

private def fallAddress : BitVec 64 × StepKind → Option (Nat × Nat)
  | (pc,.ord _ (.fall dst)) => some (pc.toNat,dst.toNat)
  | _ => none

/-- The measured main routine and the three panic callees contain every
straight row used by the two public send sites. -/
private def publicRows := F400980P0.entries ++ F400980P1.entries ++ F400980P2.entries ++
  F4003f0.entries ++ F405e30.entries ++ F405e40.entries

private theorem public_rows_checked : StepRegion publicRows := by
  intro p mem
  simp only [publicRows,List.mem_append,or_assoc] at mem
  rcases mem with a | a | a | a | a | a
  · exact F400980P0.step_region p a
  · exact F400980P1.step_region p a
  · exact F400980P2.step_region p a
  · exact F4003f0.step_region p a
  · exact F405e30.step_region p a
  · exact F405e40.step_region p a

private theorem public_straight_step {h s w i u es n}
    (inv : Invariant installed h s w) (active : Control.selected s)
    (row : (s.RIP.toNat,n) ∈ publicRows.filterMap fallAddress)
    (step : Engine.step P s (.run i) = .next u es) : Control.selected u ∧ u.RIP.toNat = n := by
  obtain ⟨⟨pc,kind⟩,member,lands⟩ := List.mem_filterMap.mp row
  cases kind with
  | sys => cases lands
  | ord se how =>
    cases how <;> try cases lands
    rename_i dst
    obtain ⟨atPC,atNext⟩ := Prod.mk.inj (Option.some.inj lands)
    have checked := public_rows_checked _ member inv active (BitVec.toNat_inj.mp atPC.symm) step
    obtain ⟨state,_,after,_,_⟩ := checked
    exact ⟨⟨state.current.trans active.1,state.task ▸ active.2⟩,(congrArg BitVec.toNat after).trans atNext⟩

set_option maxRecDepth 8192 in
private theorem fail_rows_covered : ∀ p ∈ failStraight, p ∈ publicRows.filterMap fallAddress := by decide +kernel

set_option maxRecDepth 8192 in
private theorem document_rows_covered : ∀ p ∈ documentStraight, p ∈ publicRows.filterMap fallAddress := by decide +kernel

theorem fail_straight_rows {h s w i u es n} (inv : Invariant installed h s w) (active : Control.selected s)
    (row : (s.RIP.toNat,n) ∈ failStraight) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP.toNat = n :=
  public_straight_step inv active (fail_rows_covered _ row) step

theorem document_straight_rows {h s w i u es n} (inv : Invariant installed h s w) (active : Control.selected s)
    (row : (s.RIP.toNat,n) ∈ documentStraight) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP.toNat = n :=
  public_straight_step inv active (document_rows_covered _ row) step

end ProvableZdr.Gate.Proof
