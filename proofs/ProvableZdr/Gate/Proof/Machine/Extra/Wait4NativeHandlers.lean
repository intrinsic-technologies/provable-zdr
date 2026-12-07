import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryDevices
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryTransfer
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryExec
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryGroupExit
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryKill

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem Wait4Handler.native_handlers : Wait4Handler.All := by
  intro h s w tid a r inv mi sig call ran
  let n := (Engine.syscallNumber call.entry.context).toNat
  have sites : ∀ n ∈ childReplyNumbers,
      n ∈ [2,8,34,117,119,158,218] ∨ n ∈ [9,10,11,12,16,228,302,318] ∨ n ∈ [3,33] ∨
      n ∈ [41,42,57,61,230,293] ∨ n ∈ [0,1,19,20] ∨ n = 59 ∨ n = 62 ∨ n = 231 := by decide
  rcases sites n (KernelFrame.pending_census mi call) with admin | vm | fd | devices | io | exec | kill | exiting
  · exact Wait4Handler.admin mi call admin ran
  · exact Wait4Handler.memory mi call vm ran
  · exact Wait4Handler.descriptors mi call fd ran
  · exact Wait4Handler.devices mi call devices ran
  · exact Wait4Handler.TransferRows.transfer mi call io ran
  · exact Wait4Handler.ExecImage.dispatch mi call (BitVec.eq_of_toNat_eq exec) ran
  · exact Wait4Handler.SignalKill.dispatch inv mi call (BitVec.eq_of_toNat_eq kill) ran
  · exact Wait4Handler.GroupExit.dispatch mi sig call (BitVec.eq_of_toNat_eq exiting) ran

end ProvableZdr.Gate.Proof.Extra.KernelStop
