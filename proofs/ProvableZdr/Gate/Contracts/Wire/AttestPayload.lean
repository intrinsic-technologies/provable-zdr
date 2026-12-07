import ProvableZdr.Spec.Gate.Wire

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate

/-- Match the two constant CBOR regions and the two session fields at their
offsets in the copied request. -/
theorem attestation_copied_payload {request : List UInt8} {nonce pk : ByteArray}
    (header : request.take 33 = [161, 107, 65, 116, 116, 101, 115, 116, 97, 116, 105, 111, 110, 163, 105, 117, 115, 101, 114, 95, 100, 97, 116, 97, 246, 101, 110, 111, 110, 99, 101, 88, 32])
    (challengeBytes : (request.drop 33).take 32 = nonce.data.toList)
    (keyHeader : (request.drop 65).take 13 = [106, 112, 117, 98, 108, 105, 99, 95, 107, 101, 121, 88, 65])
    (keyBytes : request.drop 78 = pk.data.toList) :
    octets request = attestation nonce pk := by
  have whole := List.take_append_drop 33 request
  have middle := List.take_append_drop 32 (request.drop 33)
  have last := List.take_append_drop 13 (request.drop 65)
  simp only [List.drop_drop] at middle last
  rw [header] at whole
  rw [challengeBytes] at middle
  rw [keyHeader, keyBytes] at last
  rw [← last] at middle
  rw [← middle] at whole
  rw [← whole]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [attestation, octets, ByteArray.toList_data_append, List.append_assoc]
  <;> rfl

end ProvableZdr.Gate.Contracts.Wire
