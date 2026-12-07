import ProvableZdr.Spec.Gate.Wire

/-! The frozen `openLoad` as the sequence of primitive operations LOAD's crypto calls certify.

Each line is the `result` of one `Crypto.Operation` at its LOAD site:
* `Hpke.dh` — `ecdhOp` at 0x402288; `Hpke.publicKey` — `publicOp` at 0x402647;
* `labeledExtract` — `extractOp` at 0x4034ee (eae_prk), 0x403fac (psk_id_hash),
  0x40413d (info_hash), 0x4042d7 (secret);
* `labeledExpand` — `expandOp` at 0x4035f6 (shared_secret, 32), 0x4043d8 (key, 16),
  0x40484b (base_nonce, 12), 0x404a15 (exp, 32), 0x404f19 (REQ export, 16),
  0x4051b9 (REP export, 16);
* `gcmOpen` — `openOp` at 0x404d4c. -/

namespace ProvableZdr.Gate.Proof.Receive
open ProvableZdr.Spec.Gate ProvableZdr.Spec.Gate.Hpke

/-- `openLoad`, unfolded into the twelve primitive results in LOAD's call order. -/
def loadChain (sk body : ByteArray) : Option (ByteArray × Keys) := do
  guard (body.size == 97)
  let enc := body.extract 0 65
  let shared ← (do
    let dh ← Hpke.dh sk enc
    let pkR ← Hpke.publicKey sk
    let prk := labeledExtract kem .empty "eae_prk" dh
    labeledExpand kem prk "shared_secret" (enc ++ pkR) 32)
  let psk := labeledExtract suite .empty "psk_id_hash" .empty
  let infoHash := labeledExtract suite .empty "info_hash" info
  let secret := labeledExtract suite shared "secret" .empty
  let ctx := be 1 0 ++ psk ++ infoHash
  let key ← labeledExpand suite secret "key" ctx 16
  let baseNonce ← labeledExpand suite secret "base_nonce" ctx 12
  let exp ← labeledExpand suite secret "exp" ctx 32
  guard ((0 : Nat) < 2 ^ 96 - 1)
  let kw ← gcmOpen key (be 12 (fromBE baseNonce ^^^ 0)) .empty (body.extract 65 97)
  guard (kw.size == 16)
  let req ← labeledExpand suite exp "sec" reqAAD 16
  let rep ← labeledExpand suite exp "sec" repAAD 16
  return (kw, ⟨req, rep⟩)

theorem openLoad_chain (sk body : ByteArray) : openLoad sk body = loadChain sk body := by
  unfold openLoad loadChain setupBaseR decap extractAndExpand schedule Context.openMessage
    Context.exportSecret Context.nonce
  -- Keep the closed HKDF constants opaque: evaluating them would run SHA-256 in `whnf`.
  generalize labeledExtract suite .empty "psk_id_hash" .empty = psk
  generalize labeledExtract suite .empty "info_hash" info = infoHash
  generalize be 1 0 = zero
  simp only [guard, Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.bind_assoc]

end ProvableZdr.Gate.Proof.Receive
