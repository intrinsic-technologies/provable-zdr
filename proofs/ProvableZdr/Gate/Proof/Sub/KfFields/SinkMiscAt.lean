import ProvableZdr.Gate.Proof.Sub.KfFields.SinkReply
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscRows

/-! # Rows 2, 42 and 62 of PID 1 keep the sink

The catalog rows of `open`, `connect` and `kill` from their bodies (`SinkMiscRows`): PID 1's sockets
are AF_VSOCK (`MachineInv.sockets`) and its signals can be delivered (`Files.DeliveryReady`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscAt
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open SinkDispatch (KeepB dispatch_keep)
open SinkReply (KeepAt)

theorem open_at : KeepAt 2 := fun sink _ _ _ _ _ _ _ done =>
  dispatch_keep (rfl : catalog.lookup 2 = some _) (fun ran => by
    obtain ⟨_, inner, _⟩ := ProvableZdr.Gate.Proof.Walk.returning_run ran
    exact SinkMiscRows.open_row sink _ inner) done

theorem connect_at : KeepAt 42 := fun sink _ _ _ _ _ mi _ done =>
  dispatch_keep (rfl : catalog.lookup 42 = some _)
    (fun ran => SinkMiscRows.connect_row sink _ mi.sockets ran) done

theorem kill_at : KeepAt 62 := fun sink _ _ _ _ _ mi _ done =>
  dispatch_keep (rfl : catalog.lookup 62 = some _)
    (fun ran => SinkMiscRows.kill_row sink _
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) ran) done

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscAt
