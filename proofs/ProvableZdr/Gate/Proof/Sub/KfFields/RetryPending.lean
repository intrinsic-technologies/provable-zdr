import ProvableZdr.Gate.Proof.Sub.KfFields.CallReferences
import ProvableZdr.Gate.Proof.Sub.KfFields.SendPending
import ProvableZdr.Gate.Proof.Sub.KfFields.PipeRetry
import ProvableZdr.Gate.Proof.Machine.SleepDescriptors

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.KernelStop

/-- Every measured PID-1 wait returns, reblocks, or interrupts. The saved
entry is never left in the pending syscall phase after recording and both releases. -/
theorem parent_retry_no_pending {s u es answers new saved} (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (found : u.external.task? pid1 = some new) : new.phase ≠ .syscall saved := by
  obtain ⟨g,m,t,e,w,pre,post,row,phase,hist,trace,around⟩ := (KernelFrame.resume mi step).trace
  have mid : m.task? pid1 = some new := by simpa only [KernelData.task?,post.tasks] using found
  have global : g.hostFacts.nestedPidNamespace = .known false := pre.host ▸ mi.pid1.pid1Process.rootNamespace
  obtain ⟨init,hit,group,_,_⟩ := mi.pid1.pid1Process.task
  cases Option.some.inj (hit.symm.trans row)
  obtain ⟨_,facts⟩ := mi.procs
  have gate := facts.waits _ _ _ _ row phase
  have sleep {w} (kind : SleepOrPause w) (tr : Resume.RetryTrace g m pid1 t e w) : new.phase ≠ .syscall saved := by
    obtain ⟨_,_,_,_,end_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.SleepDescriptors
      ProvableZdr.Gate.Proof.sleepOrPause_rows) kind tr
    rintro pending
    rcases end_ new mid with ⟨_,p⟩ | ⟨_,_,p⟩ <;> cases pending.symm.trans p
  have read {w file} (kind : ChildFds.PipeReadOf w file) (tr : Resume.RetryTrace g m pid1 t e w) :=
    ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.PipeRetry
      ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors.pipe_outcome) kind tr mid).1 saved
  cases w <;> first | exact False.elim gate | skip
  case pipeRead => exact read (.inl ⟨_,_,rfl⟩) trace
  case pipeReadv => exact read (.inr ⟨_,_,rfl⟩) trace
  case pipeWrite => exact SendPending.pipe_no_pending global group (.scalar ..) trace mid
  case pipeWritev => exact SendPending.pipe_no_pending global group (.vector ..) trace mid
  case child => exact SendPending.child_no_pending global group trace mid
  case pause => exact sleep (.inl rfl) trace
  case sleep => exact sleep (.inr ⟨_,rfl⟩) trace
  case socket w =>
    cases w <;> first | exact False.elim gate | skip
    rename_i v
    cases v with
    | connect file => exact SendPending.connect_no_pending global group trace mid
    | send it => exact SendPending.no_pending global group trace mid
    | receive it =>
      have before := mi.fds.blockedSession row (.inl phase)
      have slot : Pid1DescriptorRetains {s with external := g} it.file := by
        simpa only [Pid1DescriptorRetains,KernelData.fileTable?,pre.tables] using before
      exact (receiveRetry_rows slot trace).noPending _ _ mid

end ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
