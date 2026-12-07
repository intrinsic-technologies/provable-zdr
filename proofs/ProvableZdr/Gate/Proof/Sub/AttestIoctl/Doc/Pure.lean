import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Contracts

/-! # `document` from the decoder's results

The checks of the ATTEST arm's decode (`map_max` count 1, text key, `map_max` count 1, text key,
byte string ending the reply) give the Spec's `document`. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate

set_option quotPrecheck false
local notation "CborHead" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.cborHead
local notation "SingleKey" => privconst% ProvableZdr.Spec.Gate.Wire ProvableZdr.Spec.Gate.singleKey

theorem singleKey_of {b : ByteArray} {pos p q : Nat} {name : String}
    (m : CborHead b pos 5 = some (1, p)) (t : CborHead b p 3 = some (name.toUTF8.size, q))
    (k : b.extract q (q + name.toUTF8.size) = name.toUTF8) :
    SingleKey b pos name = some (q + name.toUTF8.size) := by
  show (do
    let (count, p) ← CborHead b pos 5
    guard (count == 1)
    let (n, q) ← CborHead b p 3
    guard (n == name.toUTF8.size && b.extract q (q+n) == name.toUTF8)
    return q+n : Option Nat) = _
  rw [m]
  have k' := k
  simp at k'
  simp [guard, t, k']

theorem attestation_size : "Attestation".toUTF8.size = 11 := by decide
theorem document_size : "document".toUTF8.size = 8 := by decide

theorem document_of {raw : ByteArray} {p1 p2 p3 p4 n q : Nat}
    (size : raw.size ≤ 12288)
    (m1 : CborHead raw 0 5 = some (1, p1)) (t1 : CborHead raw p1 3 = some (11, p2))
    (k1 : raw.extract p2 (p2 + 11) = "Attestation".toUTF8)
    (m2 : CborHead raw (p2 + 11) 5 = some (1, p3)) (t2 : CborHead raw p3 3 = some (8, p4))
    (k2 : raw.extract p4 (p4 + 8) = "document".toUTF8)
    (bs : CborHead raw (p4 + 8) 2 = some (n, q)) (fin : q + n = raw.size) :
    document raw = some (raw.extract q raw.size) := by
  have s1 : SingleKey raw 0 "Attestation" = some (p2 + 11) := by
    have := singleKey_of (name := "Attestation") m1 (by rw [attestation_size]; exact t1)
      (by rw [attestation_size]; exact k1)
    rwa [attestation_size] at this
  have s2 : SingleKey raw (p2 + 11) "document" = some (p4 + 8) := by
    have := singleKey_of (name := "document") m2 (by rw [document_size]; exact t2)
      (by rw [document_size]; exact k2)
    rwa [document_size] at this
  show (do
    guard (raw.size ≤ 12288)
    let next ← SingleKey raw 0 "Attestation"
    let pos ← SingleKey raw next "document"
    let (n, start) ← CborHead raw pos 2
    guard (start + n == raw.size)
    return raw.extract start raw.size : Option ByteArray) = _
  simp [guard, size, s1, s2, bs, fin]

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
