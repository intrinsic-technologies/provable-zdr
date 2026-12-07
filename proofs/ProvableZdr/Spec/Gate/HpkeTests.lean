import ProvableZdr.Spec.Gate.Hpke

/-! RFC 9180 Appendix A.3.1. Published inputs and results from zdr-wire/tests/rfc9180.rs. -/
namespace ProvableZdr.Spec.Gate.Hpke.Tests

private def hex (s : String) : ByteArray := Id.run do
  let digit := fun (c : UInt8) => if c < 58 then c - 48 else c - 87
  let a := s.toUTF8
  return ⟨(Array.range (a.size / 2)).map fun i => digit a[2*i]! * 16 + digit a[2*i+1]!⟩

private def info := hex "4f6465206f6e2061204772656369616e2055726e"
private def ikm_e := hex "4270e54ffd08d79d5928020af4686d8f6b7d35dbe470265f1f5aa22816ce860e"
private def pk_em := hex "04a92719c6195d5085104f469a8b9814d5838ff72b60501e2c4466e5e67b325ac98536d7b61a1af4b78e5b7f951c0900be863c403ce65c9bfcb9382657222d18c4"
private def sk_em := hex "4995788ef4b9d6132b249ce59a77281493eb39af373d236a1fe415cb0c2d7beb"
private def ikm_r := hex "668b37171f1072f3cf12ea8a236a45df23fc13b82af3609ad1e354f6ef817550"
private def pk_rm := hex "04fe8c19ce0905191ebc298a9245792531f26f0cece2460639e8bc39cb7f706a826a779b4cf969b8a0e539c7f62fb3d30ad6aa8f80e30f1d128aafd68a2ce72ea0"
private def sk_rm := hex "f3ce7fdae57e1a310d87f1ebbde6f328be0a99cdbcadf4d6589cf29de4b8ffd2"
private def shared := hex "c0d26aeab536609a572b07695d933b589dcf363ff9d93c93adea537aeabb8cb8"
private def key := hex "868c066ef58aae6dc589b6cfdd18f97e"
private def base_nonce := hex "4e0bc5018beba4bf004cca59"
private def exporter_secret := hex "14ad94af484a7ad3ef40e9f3be99ecc6fa9036df9d4920548424df127ee0d99f"
private def pt := hex "4265617574792069732074727574682c20747275746820626561757479"
private def messages : List (Nat × ByteArray × ByteArray × ByteArray) := [
  (0, hex "436f756e742d30", hex "4e0bc5018beba4bf004cca59", hex "5ad590bb8baa577f8619db35a36311226a896e7342a6d836d8b7bcd2f20b6c7f9076ac232e3ab2523f39513434"),
  (1, hex "436f756e742d31", hex "4e0bc5018beba4bf004cca58", hex "fa6f037b47fc21826b610172ca9637e82d6e5801eb31cbd3748271affd4ecb06646e0329cbdf3c3cd655b28e82"),
  (2, hex "436f756e742d32", hex "4e0bc5018beba4bf004cca5b", hex "895cabfac50ce6c6eb02ffe6c048bf53b7f7be9a91fc559402cbc5b8dcaeb52b2ccc93e466c28fb55fed7a7fec"),
  (4, hex "436f756e742d34", hex "4e0bc5018beba4bf004cca5d", hex "8787491ee8df99bc99a246c4b3216d3d57ab5076e18fa27133f520703bc70ec999dd36ce042e44f0c3169a6a8f"),
  (255, hex "436f756e742d323535", hex "4e0bc5018beba4bf004ccaa6", hex "2ad71c85bf3f45c6eca301426289854b31448bcf8a8ccb1deef3ebd87f60848aa53c538c30a4dac71d619ee2cd"),
  (256, hex "436f756e742d323536", hex "4e0bc5018beba4bf004ccb59", hex "10f179686aa2caec1758c8e554513f16472bd0a11e2a907dde0b212cbe87d74f367f8ffe5e41cd3e9962a6afb2")]

private def exports : List (ByteArray × ByteArray) := [
  (hex "", hex "5e9bc3d236e1911d95e65b576a8a86d478fb827e8bdfe77b741b289890490d4d"),
  (hex "00", hex "6cff87658931bda83dc857e6353efe4987a201b849658d9b047aab4cf216e796"),
  (hex "54657374436f6e74657874", hex "d8f1ea7942adbba7412c6d431c62d01371ea476b823eb697e1f6e6cae1dab85a")]

private def vectorChecks : Option Bool := do
  guard ((← deriveKeyPair ikm_e) == (sk_em, pk_em))
  guard ((← deriveKeyPair ikm_r) == (sk_rm, pk_rm))
  guard ((← decap pk_em sk_rm) == shared)
  let (enc, sender) ← setupBaseS pk_rm ikm_e info
  let receiver ← setupBaseR enc sk_rm info
  guard (enc == pk_em && receiver.key == key && receiver.baseNonce == base_nonce &&
    receiver.exporterSecret == exporter_secret)
  for (seq, aad, nonce, ct) in messages do
    let s := {sender with seq}
    let r := {receiver with seq}
    let (sealedBytes, s') ← s.seal aad pt
    let (opened, r') ← r.openMessage aad ct
    guard (s.nonce == nonce && sealedBytes == ct && opened == pt &&
      s'.seq == seq + 1 && r'.seq == seq + 1)
    guard ((r.openMessage (aad.push 0) ct).isNone)
  for (label, val) in exports do
    guard ((← sender.exportSecret label 32) == val && (← receiver.exportSecret label 32) == val)
  guard ((dh sk_rm (be 65 0)).isNone && (dh sk_rm (pk_em.extract 0 33)).isNone)
  guard ((dh sk_rm ((pk_em.extract 0 64).push (pk_em[64]! ^^^ 1))).isNone)
  guard ((dh sk_rm (be 1 4 ++ be 32 domain.p ++ be 32 0)).isNone)
  guard ((receiver.exportSecret .empty 8161).isNone)
  let exhausted := {sender with seq := 2^96-1}
  guard ((exhausted.seal .empty .empty).isNone)
  let (_, aad, _, ct) ← messages.head?
  guard ((receiver.openMessage aad ((ct.extract 0 (ct.size-1)).push (ct[ct.size-1]! ^^^ 1))).isNone)
  return true

#guard vectorChecks == some true
end ProvableZdr.Spec.Gate.Hpke.Tests
