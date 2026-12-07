import ProvableZdr.Gate.Proof.Crypto.Operation
import AesGcm.Proofs
import P256.Proofs
import Hkdf.Proofs.ExpandFromPrk.Contract
import Hkdf.Proofs.Extract

namespace ProvableZdr.Gate.Proof.Crypto
open X86 X86.Machine LinuxUserProofs Prelude

local instance calleeSavedBindings : Bindings := Platform.Profile.bindings 0

private theorem savedOfSameReturn {r f g : RamState} {n m : Nat}
    (run : UniqueExecution r n f) (primitive : UniqueExecution r m g)
    (saved : SysVPreserved r g) : SysVPreserved r f := by
  obtain ⟨b, boundary, _, unique⟩ := run
  obtain ⟨b', boundary', steps, _⟩ := primitive
  cases Except.ok.inj (boundary'.symm.trans boundary)
  exact (unique _ _ steps).2 ▸ saved

/-- Each primitive restores the six saved GPRs on its unique first return,
including the rejection branches of the checked decoders. -/
theorem savedOfRun (w : CryptoBridge.Wrapper) (args : (operation w).1) {r fuel f}
    (ready : MachineReady r) (valid : (operation w).2.valid r args)
    (run : UniqueExecution r fuel f) : SysVPreserved r f := by
  cases w with
  | secretKey =>
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      P256.Proofs.Calls.p256_secret_key_from_bytes_writes_secret_key_or_rejects_scalar ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | publicKey =>
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      P256.Gate.public_key_succeeds_with_status_zero ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | sec1 =>
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      P256.Proofs.Calls.p256_public_key_from_sec1_bytes_writes_public_key_or_rejects_encoding ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | ecdh =>
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      P256.Gate.ecdh_succeeds_with_status_zero ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | extract =>
    obtain ⟨_, valid⟩ := valid
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      Hkdf.Statements.hkdf_sha256_extract_writes_prk_of_salt_and_ikm ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | expand =>
    obtain ⟨_, valid⟩ := valid
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      Hkdf.Statements.hkdf_sha256_expand_writes_okm_or_rejects_lengths ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | openGcm =>
    obtain ⟨_, _, raw, _, _, saved, _⟩ :=
      AesGcm.Gate.gcm_open ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved
  | sealGcm =>
    obtain ⟨_, _, _, _, raw, _, _, saved, _⟩ :=
      AesGcm.Gate.gcm_seal ready.1 ready.2 valid
    exact savedOfSameReturn run raw saved

end ProvableZdr.Gate.Proof.Crypto
