import ProvableZdr.Gate.Proof.Sub.ChildExec.VoluntaryCases

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Attempt Sub.PhaseWindows Extra.ChildTrack

/-- A child with a pending exit_group has already passed its first allowed outcome. -/
theorem pendingExitAllowsExit (reporter : ReporterExitOrigin) : KfSigkill.AtForkSrc
    fun _ _ tid status _ _ suffix => ∀ a x b, suffix = a ++ x :: b →
      ∀ call : KernelData.PendingSyscall x.before.external tid,
        Engine.syscallNumber call.entry.context = 231 → ExitAllowed tid status a := by
  intro h s w idx q tid status prior fork suffix c inv src row emitted child pipe cut called who nr res
    a x b split call num
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs
    ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  by_cases image : childExecutable x.before tid = some 4
  · exact engineAllowsExit_of_source inv src row emitted child pipe cut called who nr res a x b split
      (Option.isSome_of_eq_some saved) image
  have atX : suffix[a.length]? = some x := by simp [split]
  have other := KfSigkill.child_ne_pid1 inv row child
  obtain ⟨⟨_,_,_,facts⟩,_,_,_,_⟩ := KfSigkill.edge_facts inv src row child cut called who nr res atX
  obtain ⟨p,ph,walk⟩ := KfSigkill.walk_at inv src row child cut called who nr res atX
    (Option.get_mem call.present)
  have apart := return_ne_dup (facts.machine.childCalls.gate.pending tid other call image)
    (by rw [num]; decide)
  obtain ⟨j,rfl⟩ := reporter_of_saved (n := 231) walk.last saved apart num (by decide) (by decide) image
  exact reporter inv row emitted child pipe cut called who nr res a x b split p j
    (by simpa [split] using walk) call num

/-- Without an exec or completed marker as the first outcome, the child has
no voluntary status in either source used by the notification stage. -/
theorem notifyExitOrigin_of_source (noTrap : KfSigkill.PreExecNoTrap)
    (writer : KfSigkill.ChildWriteReader) (reporter : ReporterExitOrigin) :
    KfSigkill.AtForkSrc fun _ _ tid status _ _ suffix =>
      ∀ a x b, suffix = a ++ x :: b → ∀ task work g code,
        x.before.external.current = some tid → x.before.external.task? tid = some task →
        task.phase = .exiting work → work.stage = .notify →
        x.before.external.process? tid.toProcessId = some g →
        g.groupExit.getD work.status = .exited code → ExitAllowed tid status a := by
  intro h s w idx q tid status prior fork suffix c inv src row emitted child pipe cut called who nr res
    a x b split task work g code _ found phase _ group reported
  apply Classical.byContradiction
  intro unseen
  have other := KfSigkill.child_ne_pid1 inv row child
  have noExec (j : Nat) (y : Edge) (lt : j < a.length) (atY : suffix[j]? = some y) :
      executed y tid = false := by
    rw [split, List.getElem?_append_left lt] at atY
    cases run : executed y tid with
    | false => rfl
    | true => exact False.elim (unseen (execAllowsExit_of_source inv src row emitted child pipe
        cut called who nr res a _ split y (List.mem_of_getElem? atY) run))
  have good (k : Nat) (le : k ≤ a.length) :
      KfSigkill.Good ⟨True, False⟩ tid (MarkerHistory.stateAt fork.after suffix k).external := by
    induction k with
    | zero => exact KfSigkill.forkFreshFor ⟨True, False⟩ inv src row emitted child pipe cut called who nr res
    | succ k ih =>
      have lt : k < a.length := by omega
      have bound : k < suffix.length := by rw [split]; simp; omega
      let y := suffix[k]
      have atY : suffix[k]? = some y := List.getElem?_eq_getElem bound
      obtain ⟨⟨_,_,invY,srcY⟩,step,noFork,before,after⟩ :=
        KfSigkill.edge_facts inv src row child cut called who nr res atY
      have old := ih (Nat.le_of_lt lt)
      rw [before] at old
      have gate := KfSigkill.gate_at inv src row child cut called who nr res atY
        (fun j z earlier => noExec j z (Nat.lt_trans earlier lt))
      have dom := KfSigkill.domain_at inv src row child cut called who nr res atY
      have noExit (call : KernelData.PendingSyscall y.before.external tid)
          (num : Engine.syscallNumber call.entry.context = 231) : False := by
        have part : suffix = suffix.take k ++ y :: suffix.drop (k+1) := by
          rw [← List.drop_eq_getElem_cons bound, List.take_append_drop]
        have earlier := pendingExitAllowsExit reporter inv src row emitted child pipe cut called who nr res
          (suffix.take k) y _ part call num
        rw [split, List.take_append_of_le_length (Nat.le_of_lt lt)] at earlier
        exact unseen (by simpa using earlier.append (a.drop k))
      have edge := KfSigkill.statusStep_when noTrap writer trivial invY srcY other gate dom step
        noFork noExit old
      rw [after]
      exact edge.good.mono (fun _ => trivial)
  have atX : suffix[a.length]? = some x := by simp [split]
  obtain ⟨_,_,_,before,_⟩ := KfSigkill.edge_facts inv src row child cut called who nr res atX
  have last := good a.length (Nat.le_refl _)
  rw [before] at last
  cases committed : g.groupExit with
  | none =>
    have saved := last.work task work found (KfSigkill.work_of_exiting phase)
    simp only [committed, Option.getD_none] at reported
    rw [reported] at saved
    exact saved
  | some st =>
    simp only [committed, Option.getD_some] at reported
    exact last.group g (.exited code) group (reported ▸ committed)

/-- Assemble the notification interface from the source facts and the two
pre-exec inputs used in the child outcome proof. -/
theorem notifyExitOrigin_of_facts
    (source : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (noTrap : KfSigkill.PreExecNoTrap) (writer : KfSigkill.ChildWriteReader)
    (reporter : ReporterExitOrigin) : NotifyExitOrigin :=
  fun inv => notifyExitOrigin_of_source noTrap writer reporter inv (source inv)

end ProvableZdr.Gate.Proof.Sub.ChildExec
