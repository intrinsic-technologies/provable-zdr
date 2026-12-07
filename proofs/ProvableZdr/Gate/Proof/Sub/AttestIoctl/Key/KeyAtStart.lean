import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Public
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.SeedStatements
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Premises

/-! # `KeyAtStart` from the copy chain

At the encoder start `0x402d7e` the key slot `[0x447ac8, 0x447b09)` holds, byte for byte, the
public key the P-256 call at `0x40191a` returned, through five copies of one history:
`key_from_reload` (reload CALL `0x402d35`), `record_at_reload` (record CALL `0x401c08`),
`PairAtRecord` (intoRecord CALL `0x401bed`), `key_at_intoRecord` (save CALL `0x40194a`) and
`public_at_save` (the public-key CALL). At that CALL `SeedDrawn` gives the drawn seed in its input
buffer and `public_seen` makes it the observed argument; the draws of the CALL's history are draws
of the whole history. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- The draws of a prefix are draws of the history. -/
theorem draws_prefix {pre post : List Edge} {seed : ByteArray}
    (mem : seed ∈ (rxAt installed pre).draws) : seed ∈ (rxAt installed (pre ++ post)).draws := by
  have lists : (rxAt installed (pre ++ post)).draws =
      (rxAt installed pre).draws ++ (rxAt installed post).draws := by
    simp [rxAt, received, List.filterMap_append]
  rw [lists]
  exact List.mem_append_left _ mem

/-- **`KeyAtStart`.** `descriptor` is the seed half's `DescriptorAt`. -/
theorem key_at_start (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (publicCall : Crypto.AtCall Crypto.publicOp)
    (image : ImageCertificate .p256) (pairAtRecord : PairAtRecord) (seedDrawn : SeedDrawn)
    (descriptor : ∀ {h p w}, Invariant installed h p w → Control.selected p → p.RIP = 0x40191a →
      wordAt p 0x447aa0 0x447a50) : KeyAtStart := by
  intro h x w inv sel pc
  obtain ⟨pre1, r, tail1, _, split1, invR, selR, pcR, fromReload⟩ :=
    key_from_reload retAligned liveFrames inv sel pc
  obtain ⟨pre2, c, tail2, _, split2, invC, selC, pcC, fromRecord⟩ :=
    record_at_reload retAligned liveFrames invR selR pcR
  obtain ⟨pre3, q, tail3, _, split3, invQ, selQ, pcQ, fromInto, _⟩ := pairAtRecord invC selC pcC
  obtain ⟨pre4, sc, tail4, _, split4, invS, selS, pcS, fromSave⟩ :=
    key_at_intoRecord retAligned liveFrames invQ selQ pcQ
  obtain ⟨pre5, e, tail5, _, split5, invE, selE, pcE, call, result⟩ :=
    public_at_save publicCall image invS selS pcS
  obtain ⟨seed, pk, size, drawn, encoded, buffer⟩ := seedDrawn invE selE pcE
  have seen := public_seen publicCall invE selE pcE call (descriptor invE selE pcE) size buffer
  have atSave := result seed pk seen encoded
  have pkSize := attestation_public_key_size encoded
  refine ⟨seed, pk, size, ?_, encoded, ?_⟩
  · rw [split1, split2, split3, split4, split5]
    simp only [List.append_assoc, List.cons_append]
    exact draws_prefix drawn
  · intro j
    have j65 : j.val < 65 := pkSize ▸ j.isLt
    have s2 := fromSave ⟨j.val, j65⟩ _ (atSave j)
    have s3 := fromInto ⟨j.val, j65⟩ _ s2
    have s4 := fromRecord ⟨j.val + 32, by omega⟩ _ (by
      show Control.gateByte c.before (0x447bb0 + (j.val + 32)) = _
      rw [show 0x447bb0 + (j.val + 32) = 0x447bd0 + j.val by omega]
      exact s3)
    exact fromReload ⟨j.val, j65⟩ _ (by
      show Control.gateByte r.before (0x447b50 + j.val) = _
      rw [show 0x447b50 + j.val = 0x447b30 + (j.val + 32) by omega]
      exact s4)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key
