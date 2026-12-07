import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Contracts.Launch.Inputs
import Init.Data.ByteArray.Lemmas

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser

/-- The AES return status and the plaintext read from the in-place output at
that return. An authentication failure places no requirement on the buffer. -/
def OpenReturn (t : KernelState) (addr : Nat) (key iv aad ciphertext : ByteArray) : Prop :=
  match Hpke.gcmOpen key iv aad ciphertext with
  | none => ¬ success t
  | some plain => success t ∧ bytesAt t addr plain

theorem openReturn {s t} {args : Crypto.GcmInput} (actual : Crypto.openOp.result s t args) :
    OpenReturn t (reg s .r8) ⟨args.key.toArray⟩ ⟨args.nonce.toArray⟩ args.aad args.data := actual

private theorem plain_iff {t addr key iv aad ciphertext plain}
    (actual : OpenReturn t addr key iv aad ciphertext) (size : plain.size = ciphertext.size - 16) :
    Hpke.gcmOpen key iv aad ciphertext = some plain ↔ success t ∧ bytesAt t addr plain := by
  cases decoded : Hpke.gcmOpen key iv aad ciphertext with
  | none =>
    have bad : ¬ success t := by simpa [OpenReturn, decoded] using actual
    simp [bad]
  | some bytes =>
    obtain ⟨ok, read⟩ : success t ∧ bytesAt t addr bytes := by simpa [OpenReturn, decoded] using actual
    constructor
    · intro equal
      cases equal
      exact ⟨ok, read⟩
    · intro implied
      apply congrArg some
      have length := (gcm_open_size decoded).trans size.symm
      unfold bytesAt at read
      rw [length] at read
      exact Option.some.inj (read.symm.trans implied.2)

/-- Weight chunks use their own AAD; only the first plaintext is required to
start with the frozen checkpoint header. The final chunk uses its shorter size. -/
theorem weights {kw j} {body : ByteArray} {t addr} (index : j < chunkCount) (size : body.size = chunkSize j + 16)
    (actual : OpenReturn t addr kw (nonce 0 j) "zdr-w/v1".toUTF8 body)
    (plain : ByteArray) (length : plain.size = chunkSize j) :
    openChunk kw j body = some plain ↔ success t ∧ bytesAt t addr plain ∧
      (j ≠ 0 ∨ plain.extract 0 Llama2c.hdrLen = octets Llama2c.header) := by
  have len : plain.size = body.size - 16 := by omega
  have correct := plain_iff actual len
  have expand : openChunk kw j body =
      (Hpke.gcmOpen kw (nonce 0 j) "zdr-w/v1".toUTF8 body).bind (fun p =>
        if j ≠ 0 ∨ p.extract 0 Llama2c.hdrLen = octets Llama2c.header then some p else none) := by
    simp [openChunk, index, size, guard]
    congr 1
    funext p
    split <;> simp_all [failure]
  rw [expand, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p, decoded, check⟩
    split at check
    next header =>
      obtain rfl := Option.some.inj check
      exact ⟨(correct.mp decoded).1, (correct.mp decoded).2, header⟩
    next => contradiction
  · rintro ⟨ok, bytes, header⟩
    exact ⟨plain, correct.mpr ⟨ok, bytes⟩, by simp [header]⟩

end ProvableZdr.Gate.Proof.Receive
