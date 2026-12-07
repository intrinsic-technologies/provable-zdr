import ProvableZdr.Gate.Contracts.Wire.Frames
import ProvableZdr.Gate.Proof.Sub.SealSite.Header
import ProvableZdr.Gate.Proof.Sub.SealSite.ReplySeal

/-! The encoded reply frame in PID 1's memory (the send cut's `PreparedSend.source`).

The session waits to send `f` with `sealRep keys i m = some f`. The gate has the header and the
reply counter at 0x5510e1 (`Header.lean`) and the AES call leaves `gcmSeal … m` at 0x5510f1, so the
0x3641 bytes at 0x5510e1 are `f.encode`. This file has the parts that need no walk. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser

/-- A reply frame's encoding is the sixteen header bytes followed by the ciphertext and tag. -/
theorem reply_encode {keys : Keys} {i : Nat} {m : ByteArray} {f : Frame}
    (sealed : sealRep keys i m = some f) :
    ∃ ct, Hpke.gcmSeal keys.rep (nonce 0 i) repAAD m = some ct ∧ i < 2^64 ∧ m.size = frameSize ∧
      ct.size = frameSize + 16 ∧ f = ⟨0x82, Hpke.be 8 i ++ ct⟩ ∧ f.encode = replyHeader i ++ ct := by
  have ok : i < 2^64 ∧ m.size = frameSize := by
    apply Classical.byContradiction
    intro bad
    simp [sealRep, Bool.and_eq_true, bad, guard, failure, Alternative.failure, bind, Option.bind] at sealed
  obtain ⟨ct, gcm, rfl⟩ := ReplyFrame.sealRep_some sealed
  have size : ct.size = frameSize + 16 := (gcmSeal_size gcm).trans (by rw [ok.2])
  refine ⟨ct, gcm, ok.1, ok.2, size, rfl, ?_⟩
  have len : (Hpke.be 8 i ++ ct).size = 0x3639 := by
    rw [ByteArray.size_append, be_size, size]
    decide
  unfold Frame.encode replyHeader
  simp only [len, ByteArray.append_assoc]

/-- The header and the ciphertext, side by side, are the encoded frame. -/
theorem encoded_at {s : KernelState} {i : Nat} {ct : ByteArray} {f : Frame}
    (header : bytesAt s 0x5510e1 (replyHeader i)) (body : bytesAt s 0x5510f1 ct)
    (encoded : f.encode = replyHeader i ++ ct) : bytesAt s 0x5510e1 f.encode := by
  rw [encoded]
  refine Receive.bytesAt_append header ?_
  have size : (replyHeader i).size = 16 := by
    simp [replyHeader, be_size, show "ZG1".utf8ByteSize = 3 by decide]
  rw [size]
  exact body

end ProvableZdr.Gate.Proof.Sub.SealSite
