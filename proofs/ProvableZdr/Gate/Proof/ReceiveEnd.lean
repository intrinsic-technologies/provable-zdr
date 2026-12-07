import ProvableZdr.Gate.Proof.ReceiveReq

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate

/-- A valid END empties the input buffer and begins terminal cleanup. A
rejected END queues exactly FAIL and retains the counter for another frame. -/
theorem end_wire_result {s : Session} {keys index} (phase : s.phase = .ready keys index)
    {last body : ByteArray} (joined : s.pending ++ last = (Frame.mk 6 body).encode)
    (size : body.size = 27) :
    step s (.wire last) =
      if validEnd keys index ⟨6,body⟩ then
        {s with
          phase := .truncating
          pending := .empty
          actions := s.actions ++ #[.closeRequestFds, .truncateModel]}
      else
        {s with
          phase := .sending fail (.ready keys index)
          pending := .empty
          actions := s.actions.push (.send fail)} := by
  rw [ready_complete_frame phase last ⟨6,body⟩ joined (by change body.size < 2^32; omega)
    (by change lengthOk s.phase 6 body.size = true; rw [size]; rfl)]
  rcases s with ⟨life,ph,buf,actions⟩
  cases phase
  rfl

end ProvableZdr.Gate.Proof.Receive
