import ProvableZdr.Gate.Proof.Sub.KfChild.QuietRows
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchGate
import ProvableZdr.Gate.Proof.Machine.Carried

/-! # `GateChildQuiet`: the carried fact and its projection

`GateAt s q`: row `q` is a child task (not PID 1) that has not exec'd the engine and is not the
selected task. `GateCalm s`: every gate row of `s` is calm (`KfChild.CalmRow`: an active task in an
undecided group with no queued `SIGKILL` has no pending signal). It is carried from the source alone
(`SourceFacts.carried`), decision by decision (`ChildQuiet*.lean`).

At a source, the `SIGKILL` exemption of `CalmRow` goes away: a queued `SIGKILL` of an active task in an
undecided group makes the task dying (`MachineInv.masks`), which a valid group with no exit status
rules out (`rowQuiet_of_calm`). Every task's group is present (`tasksValid`), so the `Option.bind`
form of `GateChildQuiet` follows (`gateChildQuiet_of`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open ProvableZdr.Gate.Proof.Sub.KfChild

/-- A gate row: a child task that has not exec'd the engine and is not selected. -/
def GateAt (s : KernelState) (q : Tid) : Prop :=
  q ≠ pid1 ∧ childExecutable s q ≠ some 4 ∧ s.external.current ≠ some q

/-- Every gate row is calm. -/
def GateCalm (s : KernelState) : Prop := CalmRows (GateAt s) s.external

/-- A task of a reached state has a group with no exit status. -/
theorem group_of_task {s : KernelState} (mi : MachineInv s) {q : Tid} {t : Task}
    (found : s.external.task? q = some t) :
    ∃ p, s.external.process? t.process = some p ∧ p.exitStatus = none := by
  obtain ⟨_, facts⟩ := mi.procs
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
    (q, t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at valid
  have any := valid.1.1.1.1.1.2
  cases hp : s.external.process? t.process with
  | none => simp [hp] at any
  | some p => exact ⟨p, rfl, by simpa [hp] using any⟩

/-- At a source, a calm child row is quiet: a queued `SIGKILL` would make the task dying. -/
theorem rowQuiet_of_calm {s : KernelState} (mi : MachineInv s) {q : Tid}
    (calm : CalmRow s.external q) : RowQuiet s.external q := by
  intro t g found group active live
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨g', hg', status⟩ := group_of_task mi found
  rw [group] at hg'
  cases hg'
  apply calm t g found group active live
  intro info mem killed
  have gp : s.external.process? q.toProcessId = some g := facts.leaders q t found ▸ group
  have dying := mi.masks.2 q t g found gp active live info mem killed
  let fatal : ExitStatus → Bool := fun st => match st with
    | .killed sig _ => sig == Signal.SIGKILL
    | _ => false
  change ((s.external.process? q.toProcessId).any (fun p => p.groupExit.any fatal || p.exitStatus.any fatal) ||
    (s.external.task? q).any (fun t => t.exitWork.any (fun w => fatal w.status))) = true at dying
  simp [gp, found, active, live, status] at dying

/-- `GateChildQuiet` from the carried `GateCalm`. -/
theorem gateChildQuiet_of
    (carried : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → GateCalm s) :
    Extra.EngineReplay.GateChildQuiet := by
  intro h s w tid t inv src child engine other found active undecided
  have mi := src.machine
  obtain ⟨p, hp, _⟩ := group_of_task mi found
  rw [hp, Option.bind_some] at undecided
  exact rowQuiet_of_calm mi (carried inv src tid ⟨child, engine, other⟩) t p found hp active
    undecided

end ProvableZdr.Gate.Proof.Sub.KfFields.ChildQuiet
