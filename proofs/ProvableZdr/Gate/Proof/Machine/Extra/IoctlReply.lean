import ProvableZdr.Gate.Proof.Machine.Extra.ReplyCopy
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Contracts.Cleanup.OpenEvents

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

private theorem nsm_copy (k : KernelData) (task : Task) (active : k.currentTask? = some task)
    (command addr : BitVec 64) :
    Files.WriteActions.KernelKeeps (fun u => ReplyCopy.Frame k u task.space) (Nsm.ioctl command addr) := by
  apply Procs.nsm_preserves_write
  · intro ptr bytes full c last ok old run
    rcases ForkHistory.writeUserBytes_effect run with ⟨_,same⟩ | ⟨_,_,copied,_⟩
    · exact same ▸ old
    · exact old.copy active copied
  · intro u req old
    exact ⟨by rw [old.kernel],old.exe,old.peers⟩

/-- A measured ioctl returns a scalar or sends a request to the NSM device.
Its stack retries and response copies preserve each blocked peer's saved ranges. -/
theorem ioctl_reply_step {h s u w tid answers es r} (inv : Invariant installed h s w)
    (stop : KernelStop h s) (mi : MachineInv s) (noStart : NoStarting s.external)
    (call : KernelData.PendingSyscall s.external tid) (number : Engine.syscallNumber call.entry.context = 16)
    (ran : Syscalls.execute s.external 16 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let args := Ioctl.Arguments.decode (Engine.syscallArguments call.entry.context)
  have site : Transfers.IoctlSite args.descriptor.toNat s.external := ChildCases.ioctlSite mi call number
  have which : catalog.lookup 16 = some (fun raw => growingStacks (Ioctl.execute (.decode raw))) := rfl
  obtain ⟨last,acted,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release which ran
  have result : ∃ v grown, r.outcome = .returns v ∧ KernelFrame.Grows s.external grown ∧
      ReplyCopy.Frame grown last.kernel call.task.space := by
    apply KernelFrame.stack_retries (Q := fun out k => ∃ v grown, out = .returns v ∧
      KernelFrame.Grows s.external grown ∧ ReplyCopy.Frame grown k call.task.space) _ acted
    intro c last out growth run
    have atFd := growth.induct_state (A := Transfers.IoctlSite args.descriptor.toNat) site
      (fun _ id start count region _ prior => prior.grow id start count region.permissions region.kind)
    obtain ⟨v,rfl,same | ⟨start,source,body⟩⟩ := Transfers.ioctl_result args atFd run
    · exact ⟨v,_,rfl,growth,same ▸ ReplyCopy.Frame.refl ..⟩
    · refine ⟨v,_,rfl,growth,?_⟩
      exact nsm_copy c.kernel call.task (ReplyCopy.current_of_growth growth call) _ _
        (source ▸ ReplyCopy.Frame.refl ..) body
  obtain ⟨v,grown,returned,growth,copied⟩ := result
  have final := release (copied.noKvm growth mi.pid1.noKvm)
  exact ReplyCopy.Frame.finish inv stop mi noStart call returned growth (final ▸ copied) finish

end ProvableZdr.Gate.Proof.Extra.KernelStop
