import ProvableZdr.Gate.Proof.Sub.ChildExec.VoluntaryWindow
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalReporter

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Contracts.Attempt Sub.PhaseWindows

def ExitAllowed (tid : Tid) (status : PipeId) (es : List Edge) : Prop :=
  firstPreExecOutcome tid status es = some .execCommitted ∨ firstPreExecOutcome tid status es = some .markerWritten

theorem ExitAllowed.append {tid status es} (seen : ExitAllowed tid status es) (more : List Edge) :
    ExitAllowed tid status (es ++ more) :=
  seen.imp (fun h => firstPreExecOutcome_append h more) (fun h => firstPreExecOutcome_append h more)

/-- Once an exec has occurred, a failed write cannot be the first observation:
the failed reporter's later edges never execute the engine. -/
theorem execAllowsExit_of_source : KfSigkill.AtForkSrc fun _ _ tid status _ _ suffix =>
    ∀ a b, suffix = a ++ b → ∀ x ∈ a, executed x tid = true → ExitAllowed tid status a := by
  intro h s w idx q tid status prior fork suffix c inv src row emitted child pipe cut called who nr res
    a b split x mem ex
  have obs := preExecObservation_of_exec (status := status) ex
  cases seen : firstPreExecOutcome tid status a with
  | none => cases (List.findSome?_eq_none_iff.mp seen x mem).symm.trans obs
  | some o =>
    cases o with
    | execCommitted => exact .inl seen
    | markerWritten => exact .inr seen
    | reporterBlocked =>
      obtain ⟨before,write,after_,rfl,failed,quiet⟩ := List.findSome?_eq_some_iff.mp seen
      rcases List.mem_append.mp mem with early | mem
      · cases (quiet x early).symm.trans obs
      rcases List.mem_cons.mp mem with rfl | later
      · cases obs.symm.trans failed
      obtain ⟨i,atX⟩ := List.mem_iff_getElem?.mp later
      have atW : suffix[before.length]? = some write := by simp [split]
      have index : suffix[before.length+1+i]? = some x := by
        rw [split,List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp atX).1; simp; omega),
          List.getElem?_append_right (by omega),show before.length+1+i-before.length=i+1 by omega,
          List.getElem?_cons_succ]
        exact atX
      have noExec := (KfSigkill.reporterFinal inv src row emitted child pipe cut called who nr res
        _ _ _ _ atW failed (by omega) index).1
      cases noExec.symm.trans ex

/-- A live engine has already passed one of the two allowed first outcomes.
This handles the engine's exit_group independently of the reporter branch. -/
theorem engineAllowsExit_of_source : KfSigkill.AtForkSrc fun _ _ tid status _ _ suffix =>
    ∀ a x b, suffix = a ++ x :: b → (Extra.taskResume? x.before tid).isSome = true →
      childExecutable x.before tid = some 4 → ExitAllowed tid status a := by
  intro h s w idx q tid status prior fork suffix c inv src row emitted child pipe cut called who nr res
    a x b split live image
  by_cases ready : ExitAllowed tid status a
  · exact ready
  · exfalso
    apply KfSigkill.gate_at inv src row child cut called who nr res
      (k := a.length) (x := x) (by simp [split]) _ live image
    intro j y lt atY
    rw [split,List.getElem?_append_left lt] at atY
    cases ran : executed y tid with
    | false => rfl
    | true => exact (ready (execAllowsExit_of_source inv src row emitted child pipe cut called who nr res a _ split
        y (List.mem_of_getElem? atY) ran)).elim

theorem engineAllowsExit : AtFork fun _ _ tid status _ _ suffix =>
    ∀ a x b, suffix = a ++ x :: b → (Extra.taskResume? x.before tid).isSome = true →
      childExecutable x.before tid = some 4 → ExitAllowed tid status a :=
  fun inv => engineAllowsExit_of_source inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.ChildExec
