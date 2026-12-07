import ProvableZdr.Gate.Proof.Sub.ChildExec.LaunchOther
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sampled
import ProvableZdr.Gate.Proof.Sub.PostForkRows.Sites
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Fork
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Kill
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Wait
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterStdoutBound
import ProvableZdr.Gate.Proof.Sub.PostForkRows.ReadSites
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Description
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupSockets

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser Sub.Pid1OpenSites.Launch

/-- The address-space row of PID 1 across a child group exit that publishes a status. -/
def PublishedExitGroupSpace : Prop :=
  ∀ {h s w u es tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → MachineInv s → tid ≠ pid1 →
    s.external.pendingSyscall? tid = some call → (Engine.syscallNumber call.entry.context).toNat = 231 →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es →
    (∃ pid st, Event.exit pid st ∈ es) → r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩

theorem publishedExitGroupKeepsParent_of_space
    (site : Extra.KernelStop.Pid1SocketFiles.LastSocketCloseBeforeFork) (space : PublishedExitGroupSpace) :
    PublishedExitGroupKeepsParent := by
  intro h s w u es tid answers r call inv mi other pending num raw done_ published
  have nr : Engine.syscallNumber call.entry.context = 231 := BitVec.eq_of_toNat_eq num
  have sockets := exitGroup_sockets inv mi site call other nr raw
  refine exitGroupParent_of_resources inv mi call other nr raw done_
    ⟨space call inv mi other pending num raw done_ published,exitGroup_waitFiles inv mi call other nr raw,?_⟩
  intro file
  cases shape : file.target <;>
    simp [installed,vsockAPI,KernelData.socketForTarget?,KernelData.socket?,shape,sockets]

end ProvableZdr.Gate.Proof.Sub.ChildExec
