import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunArrivals
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildGateRows

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Extra Extra.ChildTrack

/-- Recover the issue PC, registers, CPU state and opcode in the selected child's source
state. The archived fork supplies the bound used on the reporter's status descriptor. -/
theorem sourceIssue {h s w tid i mid} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before) (supply : PreExecRunOperands h s)
    (owner : KernelData.UserExecution s.external tid) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (issued : Attempt.run P s owner i = .syscall mid) :
    ∃ site ∈ ChildCases.preExecSites, AtSite s i site := by
  obtain ⟨image,ready,pre,f,tail,p,ph,cut,birth,live,walk,facts⟩ := supply other owner gate
  have atFork : (pre ++ f :: tail)[pre.length]? = some f := by simp
  obtain ⟨v,atSource⟩ := inv.prefix pre.length f (cut ▸ atFork)
  have before : Invariant installed pre f.before v := by simpa [cut] using atSource
  have machine := machines f (by simp [cut])
  have small := (birth.statusFd_bounds before machine (CallSetup.last_segment (cut ▸ inv.reached)).1).2
  exact issueAt (runningPhase owner gate walk.last) walk.last owner (user_execution_lookup owner)
    image (ready i) facts small issued

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
