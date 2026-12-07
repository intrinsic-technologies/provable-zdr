import ProvableZdr.Gate.Proof.AttestReturnPremises

/-! # `attestIoctlNsm`: the statements

`AttestIoctlNsmOk` is proved from the request the encoder writes between its start `0x402d7e`
and its length load `0x402eb8` (`mov rax,[rsp+0x90]`). That is AT4's `exec_encoder_payload`
(`Sub/Port/AttestLoadCursor.lean`): the request is `attestPrefix`, the 32 bytes at
`0x4510c0`, `attestKeyHeader` and the 65 bytes at `0x447ac8`, all as they were at `0x402d7e`.
The consumer is `attestation_request_from_memory`.

The two premises say what the two sources hold at `0x402d7e`:
* `NonceAtStart`: the nonce buffer holds the transcript's challenge;
* `KeyAtStart`: the key slot holds the public key of a drawn seed. The transcript's `sk` is that
  seed at the ioctl's completion, from the retry interval (`Assembly.sk_of_drawn`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl
open Spec Spec.Gate LinuxUser Contracts.Wire X86 X86Proofs X86.UserProcess

/-- The nonce buffer holds the transcript's challenge at the encoder start. -/
def NonceAtStart : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402d7e →
    ∃ nonce, challenge (rxAt installed h) = some nonce ∧
      ∀ j : Fin nonce.size, Control.gateByte s (0x4510c0+j.val) = some nonce[j.val]

/-- The key slot holds the public key of a drawn seed at the encoder start. -/
def KeyAtStart : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402d7e →
    ∃ seed pk, seed.size = 32 ∧ seed ∈ (rxAt installed h).draws ∧ Hpke.publicKey seed = some pk ∧
      ∀ j : Fin pk.size, Control.gateByte s (0x447ac8+j.val) = some pk[j.val]

/- The assembly is `Assembly.attestIoctlNsm_of_parts`; it also takes
`AttestWalk.SessionAtEncoder` (`rbx_session`), `RetryHistory` (the existing leaf
`ZdrInstance.attestRetryHistory`) and `DrawingOrigin` (`AttestDrawingOrigin`). -/

end ProvableZdr.Gate.Proof.Sub.AttestIoctl
