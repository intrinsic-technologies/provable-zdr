import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketHistory
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser

/-- Every open socket description in a reached kernel has a PID-1 descriptor. -/
def Pid1HoldsSockets : Prop :=
  ∀ {h s w}, Invariant installed h s w → SocketsInPid1Table s

/-- At init's last-descriptor socket close, the pre-fork history excludes
foreign descriptor tables, parked peer references and queued ancillary rights.
All other edges preserve or install an init descriptor for each socket. -/
theorem pid1HoldsSockets_of_site_archive (site : Pid1SocketFiles.LastSocketCloseBeforeFork)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : SocketsInPid1Table s := by
  let R := fun (pre : List Edge) (state : KernelState) => Pid1SocketFiles.Holds state.external ∧
    (AttemptPriorForksFail pre → Pid1SocketFiles.BootStorage state.external)
  suffices all : R h s from all.1
  apply Pid1SocketFiles.history (R := R) inv src
  · exact fun loaded => ⟨Pid1SocketFiles.boot loaded,fun _ => Pid1SocketFiles.BootStorage.boot loaded⟩
  · intro pre s d u es p v before source next target prior accepted
    exact ⟨Pid1SocketFiles.step before source target prior.1
        (Pid1SocketFiles.BootStorage.sole_of_site site before prior.2) accepted,
      Pid1SocketFiles.BootStorage.step before source.machine source.extra.prefixRest.noStarting next prior.2 accepted⟩

/-- The heartbeat close site is the sole application-specific premise. -/
theorem pid1HoldsSockets_of_site (site : Pid1SocketFiles.LastSocketCloseBeforeFork)
    : Pid1HoldsSockets := fun inv => pid1HoldsSockets_of_site_archive site inv inv.sourceFacts

end ProvableZdr.Gate.Proof.Extra.KernelStop
