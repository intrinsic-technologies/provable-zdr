import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Frames

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

/-- The material returned by the reference document decoder is a slice of its
bounded raw NSM reply, including a possible empty document. -/
theorem document_size {raw doc : ByteArray} (decoded : document raw = some doc) :
    doc.size ≤ raw.size ∧ raw.size ≤ 12288 := by
  unfold document at decoded
  by_cases bound : raw.size ≤ 12288
  · simp only [bound, guard, pure, bind,
      Option.bind_eq_some_iff] at decoded
    obtain ⟨_, _, _, _, _, _, ⟨_, start⟩, _, _, _, result⟩ := decoded
    obtain rfl := Option.some.inj result
    exact ⟨by simp [ByteArray.size_extract], bound⟩
  · simp [bound, guard, failure, Alternative.failure, bind, Option.bind] at decoded

/-- Every public or sealed frame admitted by the ledger fits the release's
send buffer, the u32 length field, and one 64-KiB VSOCK packet. -/
theorem public_frame_bound {rx f} (pub : publicOrSealed rx f) : f.body.size ≤ 13881 := by
  rcases pub with rfl | ⟨raw, doc, _, decoded, rfl⟩ | ⟨_, k, _, _, seals⟩
  · decide
  · have ⟨h, r⟩ := document_size decoded
    dsimp
    omega
  · rcases seals with ready | ⟨i, plain, reply⟩
    · rw [ready_size ready]; decide
    · exact Nat.le_of_eq (reply_size reply).2

theorem ledger_encodable {rx fs ready i} (l : Ledger rx fs ready i) :
    ∀ f ∈ fs, f.body.size < 2^32 := by
  intro f mem
  have bound := public_frame_bound (l.authorized f mem)
  omega

/-- The return-length constants in gate_main count the cleartext header and
the REP counter as well as all ciphertext and tag bytes. -/
theorem ready_write_length {k f} (sealed : sealReady k = some f) : f.encode.size = 29 := by
  rw [encoded_size, ready_size sealed]

theorem reply_write_length {k i plain f} (sealed : sealRep k i plain = some f) :
    f.encode.size = 0x3641 := by rw [encoded_size, (reply_size sealed).2]

end ProvableZdr.Gate.Contracts.Wire
