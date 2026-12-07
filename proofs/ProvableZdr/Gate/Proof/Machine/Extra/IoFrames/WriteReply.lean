import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ModelWriteReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadOnlyReply
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteCase
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.MarkerWrite
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteNonFile

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem writeReply : ForNumber 1 RowsSocketsDescriptions := by
  intro h s w tid answers r call inv mi sites pending number ran
  let raw := Engine.syscallArguments call.entry.context
  rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq number] at ran
  cases scalarWriteTarget mi call number (Sub.Pid1FdSources.markerWriteExcluded inv mi sites call pending number) with
  | other target => exact write_reply_nonfile raw call mi inv.endpoint.noKvm target ran
  | readOnly f ro bound =>
    intro _
    rw [readonly_write_kernel ro bound inv.endpoint.noKvm ran]
    exact TransferFrame.afterGrowth call (.refl _ _) rfl (.refl _) raw mi.sockets
  | model f parent found kind writable bound =>
    subst tid
    exact model_write_reply inv mi call
      (pendingModelWriteDomain inv sites call pending number found kind writable) kind bound ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
