import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.VoluntaryCases

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Attempt Extra Extra.ChildTrack Sub.ChildExecPath

/-- A pending child exit_group is justified by this attempt's own earlier exec
or by its successful marker write, traced through the saved write result. -/
theorem reporterExitOrigin_of_source : KfSigkill.AtForkSrc fun _ _ tid status _ fork suffix =>
    ∀ a x b, suffix = a ++ x :: b → ∀ p j, Walk rules tid p fork.after a (.reporter j) x.before →
      ∀ call : KernelData.PendingSyscall x.before.external tid,
      Engine.syscallNumber call.entry.context = 231 → ExitAllowed tid status a := by
  intro h s w idx q tid status prior fork suffix c inv src row emitted child pipe cut called who nr res
    a x b split _ _ _ call num
  by_cases exec : ∃ y ∈ a, executed y tid = true
  · obtain ⟨y,mem,ok⟩ := exec
    exact execAllowsExit_of_source inv src row emitted child pipe cut called who nr res a (x :: b) split y mem ok
  have noExec : ∀ y ∈ a, executed y tid = false := by
    intro y mem
    cases eq : executed y tid with
    | false => rfl
    | true => exact (exec ⟨y,mem,eq⟩).elim
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  by_cases image : childExecutable x.before tid = some 4
  · exact engineAllowsExit_of_source inv src row emitted child pipe cut called who nr res a x b split
      (Option.isSome_of_eq_some saved) image
  obtain ⟨lo,_,_⟩ := (inv.endpoint.refined.attempts.processes idx q row).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have atX : suffix[a.length]? = some x := by simp [split]
  obtain ⟨pre,p,ph,v,atCut,facts,birth,live,walk,channel⟩ :=
    KfSigkill.walkSource_at inv src row child cut called who nr res atX (Option.get_mem call.present)
  have takeEq : suffix.take a.length = a := by simp [split]
  rw [takeEq] at atCut facts live walk
  have pipeEq := Option.some.inj (pipe.symm.trans channel)
  subst status
  have apart := return_ne_dup (facts.machine.childCalls.gate.pending tid other call image) (by rw [num]; decide)
  obtain ⟨j,rfl⟩ := reporter_of_saved (n := 231) walk.last saved apart num (by decide) (by decide) image
  have inside : ¬ Outside x.before tid := by
    intro out
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    obtain ⟨work,bad⟩ := (out _ found).resolve_left image
    rw [phase] at bad
    cases bad
  exact ReporterExit.pending_exit
    (ReporterExit.archived_positions atCut facts other rfl birth live walk inside noExec) walk.last call num

theorem reporterExitOrigin : ReporterExitOrigin :=
  fun inv => reporterExitOrigin_of_source inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Sub.ChildExec
