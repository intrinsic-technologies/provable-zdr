import Standards.NIST.EllipticCurves.P256
import Standards.SECG.ECC.Keys
import Standards.SECG.ECC.Points
import Standards.RFC.HKDF
import Standards.NIST.AES
import Standards.NIST.GCM

/-! RFC 9180 §§4–7. Base mode, suite (0x0010, 0x0001, 0x0001).
The session (§4.1) interprets getrandom draws directly as secret scalars.
RFC DeriveKeyPair is used by deterministic senders and Appendix A tests. -/
namespace ProvableZdr.Spec.Gate.Hpke
open Standards.NIST Standards.SECG.ECC Standards.RFC

abbrev be := Encoding.natToOctets
abbrev fromBE := Encoding.octetsToNat
def kem := "KEM".toUTF8 ++ be 2 0x10
def suite := "HPKE".toUTF8 ++ be 2 0x10 ++ be 2 1 ++ be 2 1

def labeledExtract (id salt : ByteArray) (label : String) (ikm : ByteArray) : ByteArray :=
  HKDF.extract .sha256 salt ("HPKE-v1".toUTF8 ++ id ++ label.toUTF8 ++ ikm)

def labeledExpand (id prk : ByteArray) (label : String) (info : ByteArray) (len : Nat) :=
  HKDF.expand .sha256 prk (be 2 len ++ "HPKE-v1".toUTF8 ++ id ++ label.toUTF8 ++ info) len

abbrev domain := EllipticCurves.P256.domain
def publicKey (sk : ByteArray) : Option ByteArray :=
  (Keys.publicKey domain sk).map (Points.encodePoint domain false)

def deriveKeyPair (ikm : ByteArray) : Option (ByteArray × ByteArray) :=
  let prk := labeledExtract kem .empty "dkp_prk" ikm
  (List.range 256).findSome? fun i => do
    let sk ← labeledExpand kem prk "candidate" (be 1 i) 32
    return (sk, ← publicKey sk)

def dh (sk pk : ByteArray) : Option ByteArray := do
  guard (pk.size == 65 && pk.data[0]? == some 4)
  let peer ← Points.decodePublicKey domain (fun _ => none) pk
  Keys.sharedSecret domain sk peer

def extractAndExpand (secret enc pkR : ByteArray) :=
  labeledExpand kem (labeledExtract kem .empty "eae_prk" secret) "shared_secret" (enc ++ pkR) 32

def decap (enc skR : ByteArray) : Option ByteArray := do
  extractAndExpand (← dh skR enc) enc (← publicKey skR)

def encap (pkR ikmE : ByteArray) : Option (ByteArray × ByteArray) := do
  let (skE, enc) ← deriveKeyPair ikmE
  return (enc, ← extractAndExpand (← dh skE pkR) enc pkR)

inductive Role | sender | receiver
structure Context (role : Role) where
  key : ByteArray
  baseNonce : ByteArray
  exporterSecret : ByteArray
  seq : Nat := 0

def schedule (role : Role) (shared info : ByteArray) : Option (Context role) := do
  let ctx := be 1 0 ++ labeledExtract suite .empty "psk_id_hash" .empty ++
    labeledExtract suite .empty "info_hash" info
  let secret := labeledExtract suite shared "secret" .empty
  return { key := ← labeledExpand suite secret "key" ctx 16
           baseNonce := ← labeledExpand suite secret "base_nonce" ctx 12
           exporterSecret := ← labeledExpand suite secret "exp" ctx 32 }

def setupBaseR (enc skR info : ByteArray) : Option (Context .receiver) := do
  schedule .receiver (← decap enc skR) info

def setupBaseS (pkR ikmE info : ByteArray) : Option (ByteArray × Context .sender) := do
  let (enc, shared) ← encap pkR ikmE
  return (enc, ← schedule .sender shared info)

def Context.exportSecret {r : Role} (ctx : Context r) (label : ByteArray) (len : Nat) :=
  labeledExpand suite ctx.exporterSecret "sec" label len

private def bits (s : ByteArray) := GCM.bitsOfBytes s.data.toVector

private def cipher (key : ByteArray) : Option (Vector Bool 128 → Vector Bool 128) :=
  if h : key.data.size = 16 then
    some fun x => GCM.bitsOfBytes (AES.cipher .aes128 ⟨key.data, h⟩ (GCM.bytesOfBits x))
  else none

def gcmSeal (key nonce aad plain : ByteArray) : Option ByteArray := do
  guard (nonce.size == 12 && GCM.SupportedLengths.maximum.A (8 * aad.size) &&
    GCM.SupportedLengths.maximum.P (8 * plain.size))
  let (c, t) := GCM.GCM_AE (← cipher key) 128 (bits nonce) (bits plain) (bits aad)
  return ⟨(GCM.bytesOfBits c).toArray ++ (GCM.bytesOfBits (k := 16) t).toArray⟩

def gcmOpen (key nonce aad sealedBytes : ByteArray) : Option ByteArray := do
  guard (nonce.size == 12 && sealedBytes.size ≥ 16)
  let cut := sealedBytes.size - 16
  let c := sealedBytes.extract 0 cut
  let tag := sealedBytes.extract cut sealedBytes.size
  let p ← GCM.GCM_AD (← cipher key) 128 .maximum (bits nonce) (bits c) (bits aad) (bits tag)
  return ⟨(GCM.bytesOfBits p).toArray⟩

def Context.nonce {r : Role} (c : Context r) : ByteArray :=
  be 12 ((fromBE c.baseNonce) ^^^ c.seq)

def Context.seal (c : Context .sender) (aad pt : ByteArray) :
    Option (ByteArray × Context .sender) := do
  guard (c.seq < 2 ^ 96 - 1)
  return (← gcmSeal c.key c.nonce aad pt, {c with seq := c.seq + 1})

def Context.openMessage (c : Context .receiver) (aad ct : ByteArray) :
    Option (ByteArray × Context .receiver) := do
  guard (c.seq < 2 ^ 96 - 1)
  return (← gcmOpen c.key c.nonce aad ct, {c with seq := c.seq + 1})

end ProvableZdr.Spec.Gate.Hpke
