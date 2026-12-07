import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveEdge
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # A non-init process survives every edge but PID 1's `wait4`

Across an edge that is not a PID-1 `wait4`, a present process other than PID 1 stays in the
table. PID 1 keeps SIGCHLD at `SIG_DFL` (namespace init has no signal action,
`Survive.InitActionsEmpty`), so a child's exit never reaps it automatically. The case split is
`childSurvivesEdge`, for any present non-init process rather than the outstanding
child:
* the PID bounds come from `processesValid` (`process_bounds`, copied);
* the reaping disjuncts of `Survive.replyEdge` and `resume_records` are PID-1 `wait4` calls,
  which the hypothesis excludes.

This module stays below `Machine.Extra`. `ProcessKept.processKept` is the form from
`SourceFacts`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.MTruncate

/-- Copy of the private `Extra.KernelStop.process_bounds` (`Machine/Extra/Wait4Live.lean`). -/
private theorem process_bounds {k : KernelData} {id : ProcessId} {proc : Process}
    (valid : k.processesValid = true) (found : k.process? id = some proc) :
    0 < id.val ∧ id.val < pidMaxLimit := by
  letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨by
    intro a b eq
    cases a; cases b
    simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
    exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)⟩
  simp only [KernelData.processesValid, Bool.and_eq_true] at valid
  have row := List.all_eq_true.mp valid.2 (id,proc) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at row
  exact row.1.1.1

/-- A present process other than PID 1 survives an edge that is not a PID-1 `wait4`, from the
machine invariant, the `KernelStop` record and init's empty signal table at the source. -/
theorem processKept_of {h s w d u es} {tid : Tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (stop : Extra.KernelStop h s) (empty : Survive.InitActionsEmpty s.external)
    (step : Engine.step P s d = .next u es)
    (noWait : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 61)
    (other : tid ≠ pid1) (present : (s.external.process? tid.toProcessId).isSome) :
    (u.external.process? tid.toProcessId).isSome := by
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨p, found⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨pos, small⟩ := process_bounds facts.groups found
  have lo : 1 < tid.val := by
    have ne1 : tid.val ≠ 1 := fun eq => other (by cases tid; cases eq; rfl)
    change 0 < tid.val at pos
    omega
  have m : Survive.Present tid.toProcessId s.external := Std.TreeMap.mem_iff_isSome_getElem?.mpr present
  have back : ∀ {k : KernelData}, Survive.Present tid.toProcessId k →
      (k.process? tid.toProcessId).isSome = true :=
    fun q => Std.TreeMap.mem_iff_isSome_getElem?.mp q
  cases d with
  | run i => exact back (Survive.Keeps.runEdits (KernelFrame.run mi step).edits _ m)
  | reply a =>
    rcases Survive.replyEdge inv mi empty m small step with keep | ⟨c, n, seen, ctid, nr, _⟩
    · exact back keep
    · exact absurd nr (noWait c seen ctid)
  | resume t a =>
    rcases Survive.resume mi m small step with keep | ⟨task, entry, wait, found, phase, pr⟩
    · exact back keep
    · obtain ⟨c, n, seen, ctid, nr, _⟩ := resume_records mi stop lo small found phase pr
      exact absurd nr (noWait c seen ctid)
  | schedule t => exact back (Survive.Keeps.of_rows (KernelFrame.schedule mi step).rows _ m)
  | network id event => exact back (Survive.Keeps.network step _ m)
  | trigger id a => exact False.elim (KernelFrame.accepted mi step)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact False.elim (KernelFrame.accepted mi step)

end ProvableZdr.Gate.Proof.KfSigkill
