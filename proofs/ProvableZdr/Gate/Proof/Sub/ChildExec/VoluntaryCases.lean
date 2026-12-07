import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitWorkStatus
import ProvableZdr.Gate.Proof.Sub.ChildExec.VoluntaryEngine

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Contracts.Attempt Sub.PhaseWindows Extra.ChildTrack

/-- A gate child's pending exit_group is the exit arm of this fork's reporter. -/
def ReporterExitOrigin : Prop := AtFork fun _ _ tid status _ fork suffix =>
  ∀ a x b, suffix = a ++ x :: b → ∀ p j, Walk rules tid p fork.after a (.reporter j) x.before →
    ∀ call : KernelData.PendingSyscall x.before.external tid,
    Engine.syscallNumber call.entry.context = 231 → ExitAllowed tid status a

/-- At notification the kernel reports its committed status with the saved work
as fallback. A voluntary status here traces back to the call that started exit. -/
def NotifyExitOrigin : Prop := AtFork fun _ _ tid status _ _ suffix =>
  ∀ a x b, suffix = a ++ x :: b → ∀ task work g code,
    x.before.external.current = some tid → x.before.external.task? tid = some task →
    task.phase = .exiting work → work.stage = .notify →
    x.before.external.process? tid.toProcessId = some g →
    g.groupExit.getD work.status = .exited code → ExitAllowed tid status a

theorem noVoluntaryExits_of_cases (reporter : ReporterExitOrigin) (notify : NotifyExitOrigin) :
    NoVoluntaryExits := by
  apply noVoluntaryExits_of_origin
  intro h s w idx q tid status prior fork suffix c inv row emitted child pipe cut called who nr res a x b split code mem
  have src := inv.sourceFacts
  obtain ⟨lo,_,_⟩ := (inv.endpoint.refined.attempts.processes idx q row).child tid child
  have other : tid ≠ pid1 := by rintro rfl; exact Nat.lt_irrefl 1 lo
  have atX : suffix[a.length]? = some x := by simp [split]
  obtain ⟨_,_,hist,_,_,_⟩ := KfSigkill.site inv row cut called who nr res (by omega)
  obtain ⟨⟨_,before⟩,facts,ran⟩ := KfSigkill.facts_at inv src (KfSigkill.split_at hist atX)
  have dom := KfSigkill.domain_at inv src row child cut called who nr res atX
  obtain ⟨ans,decision,cur,entry | stopped⟩ := exitEventSource before dom ran mem
  · obtain ⟨call,pending,num⟩ := entry
    have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
    by_cases image : childExecutable x.before tid = some 4
    · exact engineAllowsExit inv row emitted child pipe cut called who nr res a x b split (Option.isSome_of_eq_some saved) image
    · obtain ⟨p,ph,walk⟩ := KfSigkill.walk_at inv src row child cut called who nr res atX (Option.get_mem call.present)
      have apart := return_ne_dup (facts.machine.childCalls.gate.pending tid other call image) (by rw [num]; decide)
      obtain ⟨j,rfl⟩ := reporter_of_saved (n := 231) walk.last saved apart num (by decide) (by decide) image
      exact reporter inv row emitted child pipe cut called who nr res a x b split p j
        (by simpa [split] using walk) call num
  · obtain ⟨task,work,found,phase⟩ := stopped
    rw [decision] at ran
    cases KernelFrame.reply facts.machine ran with
    | syscall call _ _ _ =>
      obtain ⟨sel,hit,issued⟩ := pendingSyscall_lookup call
      cases Option.some.inj (cur.symm.trans sel)
      cases Option.some.inj (found.symm.trans hit)
      cases phase.symm.trans issued
    | exit r sel hit ph raw done_ =>
      cases Option.some.inj (cur.symm.trans sel)
      cases Option.some.inj (found.symm.trans hit)
      cases Task.Phase.exiting.inj (phase.symm.trans ph)
      have events := (completeSyscall_exits (KfSigkill.exiting_outcome raw) done_).2.1
      obtain ⟨stage,g,group,statusEq⟩ := exitWorkStatus facts.machine other cur found raw (events ▸ mem)
      exact notify inv row emitted child pipe cut called who nr res a x b split task work g code cur found phase stage group statusEq.symm
    | start _ f ph => exact (facts.extra.prefixRest.noStarting _ _ _ _ f ph).elim

end ProvableZdr.Gate.Proof.Sub.ChildExec
