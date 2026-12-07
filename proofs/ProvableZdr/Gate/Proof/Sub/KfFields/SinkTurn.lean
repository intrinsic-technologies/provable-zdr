import ProvableZdr.Gate.Proof.Sub.KfFields.SinkMiscAt
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRWRows
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkResume

/-! # `ParentTurnKeepsSink`

The rows of PID 1 (`rows_keep`: `read` and `write` from `SinkRWRows`, `open`, `connect` and `kill`
from `SinkMiscAt`, the others in `SinkReply`) and the resume of PID 1 (`SinkResume.resume_row`)
leave only the presence of the sink after the turn (`SinkReply.SinkReaderHeld`). -/

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SinkTurn
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open SinkDispatch (KeepB PipeAt CurrentKept)
open SinkReply (RowAt RowOut RowsKeep ResumeKeep SinkReaderHeld)

theorem read_at : RowAt 0 := by
  intro sink s raw answers cpu r mi _ done
  have out := SinkReply.dispatch_out (R := fun m o => KeepB sink s.external m ∨
      (PipeAt s.external (raw.arg1.setWidth 32).toNat ∧ CurrentKept s.external m ∧
        ∃ n : Nat, n < 2^63 ∧ o = .returns (BitVec.ofNat 64 n)))
    (rfl : catalog.lookup 0 = some _)
    (fun ran => SinkRWRows.read_row sink raw mi.sockets ran)
    (fun held pe ts => held.elim (fun kept => .inl (kept.then_eq pe))
      (fun ⟨pipe, cur, count⟩ => .inr ⟨pipe, SinkReply.CurrentKept.of_tasks cur ts, count⟩))
    done
  rcases out with kept | ⟨pipe, cur, count⟩
  · exact .keep kept
  · exact .read rfl pipe cur count

theorem write_at : RowAt 1 := by
  intro sink s raw answers cpu r mi _ done
  have out := SinkReply.dispatch_out (R := fun m _ => KeepB sink s.external m ∨
      PipeAt s.external (raw.arg1.setWidth 32).toNat)
    (rfl : catalog.lookup 1 = some _)
    (fun ran => SinkRWRows.write_row sink raw mi.sockets
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) ran)
    (fun held pe _ => held.elim (fun kept => .inl (kept.then_eq pe)) .inr)
    done
  rcases out with kept | pipe
  · exact .keep kept
  · exact .write rfl pipe

theorem rows_keep : RowsKeep :=
  SinkReply.rows_keep_of read_at write_at SinkMiscAt.open_at SinkMiscAt.connect_at SinkMiscAt.kill_at

theorem resume_keep : ResumeKeep := fun mi sink allowed step stop =>
  SinkResume.resume_row mi sink allowed step stop

/-- `ParentTurnKeepsSink`, with the presence of the sink after the turn left open. -/
theorem parentTurnKeepsSink (held : SinkReaderHeld) : Extra.EngineReplay.ParentTurnKeepsSink :=
  SinkReply.parentTurnKeepsSink_of rows_keep resume_keep held

end ProvableZdr.Gate.Proof.Sub.KfFields.SinkTurn
