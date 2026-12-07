import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerOpen
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerReply

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser
open Extra.KernelStop Extra.KernelStop.IoFrames

/-- Every task that looks up the boot marker for a pending write finds a read-only description. -/
theorem markerWriteExcluded {h s w tid} (inv : Invariant installed h s w) (_mi : MachineInv s)
    (sites : IoSites h s) (call : KernelData.PendingSyscall s.external tid)
    (_pending : s.external.pendingSyscall? tid = some call)
    (_write : (Engine.syscallNumber call.entry.context).toNat = 1) : MarkerWriteExcluded s call := by
  apply Marker.ReadOnly.excluded _ call
  apply Marker.readOnly_history inv sites.prefixMachine
  intro pre x v answers u es prior machine archive old
  apply Marker.readOnly_reply_of_open machine old
  intro tid c r nr ran
  exact Marker.readOnly_open prior machine archive old c nr ran

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
