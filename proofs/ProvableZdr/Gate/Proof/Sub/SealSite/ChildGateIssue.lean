import ProvableZdr.Gate.Proof.Machine.Extra.ChildRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildIssueBytes

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- Observations at the source of the child's SYSCALL instruction. -/
def AtSite (s : KernelState) (i : StepInputs) (site : SyscallSites.Site) : Prop :=
  s.RIP.toNat = site.row.syscall ∧
  (Engine.syscallNumber (Machine.ThreadContext.capture s)).toNat = site.row.number ∧
  ReadyToStepAt i.tsc i.pageFaultPresent s ∧ VM.SyscallSetup s ∧
  CodeAt s.external s.RIP [0x0f, 0x05]

def serviceSite : ChildService → SyscallSites.Site
  | .gid => .setresgid
  | .uid => .setresuid
  | .limit => .prlimit64
  | .exec => .execve
  | .write => .write
  | .exitGroup => .exitGroup
  | .pause => .pause

private theorem service_row (svc : ChildService) :
    (serviceSite svc).row.syscall = svc.wrapper.sys ∧
    (serviceSite svc).row.number = svc.wrapper.nr := by cases svc <;> decide

private theorem number_of_rax {s : KernelState} (site : SyscallSites.Site)
    (rax : ((Machine.ThreadContext.capture s).get .rax).toNat = site.row.number) :
    (Engine.syscallNumber (Machine.ThreadContext.capture s)).toNat = site.row.number := by
  simp only [Engine.syscallNumber, BitVec.toNat_setWidth, rax]
  cases site <;> decide

/-- All three dup2 calls share the same number and instruction in the child image. -/
theorem dupSite {s tid i} (owner : KernelData.UserExecution s.external tid)
    (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (number : DupNumber s tid) (pc : s.RIP.toNat = 0x400190) : AtSite s i .dup2 := by
  have rax := number _ (resume_live owner) (.inl ⟨rfl, pc⟩)
  exact ⟨pc, number_of_rax .dup2 rax, ready, setup, (wrapper_code .dup2 owner image pc).1⟩

/-- The same physical row gives the four post-dup services and the three reporter calls. -/
theorem serviceAt {s tid i} (svc : ChildService) (owner : KernelData.UserExecution s.external tid)
    (image : VM.CodeInSpace Img.image s.external owner.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (setup : VM.SyscallSetup s)
    (number : ServiceNumber s tid svc) (pc : s.RIP.toNat = svc.wrapper.sys) :
    AtSite s i (serviceSite svc) := by
  have atSite := pc.trans (service_row svc).1.symm
  have rax := number _ (resume_live owner) (.inl ⟨rfl, pc⟩)
  exact ⟨atSite, number_of_rax (serviceSite svc) (rax.trans (service_row svc).2.symm),
    ready, setup, (wrapper_code _ owner image atSite).1⟩

theorem runningPhase {s tid p ph} (owner : KernelData.UserExecution s.external tid)
    (gate : childExecutable s tid ≠ some 4) (held : Holds rules tid p ph s) : PreExecPhase ph := by
  cases ph with
  | setup j => exact .setup j
  | reporter j => exact .reporter j
  | engine => exact (gate held.2).elim
  | retired => cases held.2.symm.trans (TaskAt.lookup owner.toTaskAt)
  | engineExit | killed | loaderDeath | reporterExit => cases held.2.symm.trans (resume_live owner)

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
