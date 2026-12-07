import ProvableZdr.Gate.Contracts.CallSetup.ScalarSource
import ProvableZdr.Gate.Contracts.CallSetup.SetupEcdh
import ProvableZdr.Gate.Contracts.CallSetup.SetupSec1Decode
import ProvableZdr.Gate.Contracts.CallSetup.PointConsumerWords
import P256.Proofs.SecretKeyFromBytes.Encoding

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate Crypto LinuxUser Standards.SECG.ECC

/-- The uncompressed SEC1 decoder returns the same 65 bytes on success. -/
theorem sec1_reencode {enc : ByteArray} {pt : Curve.Point} (size : enc.size = 65)
    (tag : enc.data[0]? = some 4) (ok : Points.decodePublicKey Hpke.domain (fun _ => none) enc = some pt) :
    Points.encodePoint Hpke.domain false pt = enc := by
  let left := enc.extract 1 33
  let right := enc.extract 33 65
  let q := Curve.Point.affine (Encoding.octetsToNat left) (Encoding.octetsToNat right)
  have width : (Hpke.domain.p.log2 + 8) / 8 = 32 := by decide +kernel
  have single : (enc == (⟨#[0]⟩ : ByteArray)) = false := by
    apply beq_eq_false_iff_ne.mpr
    rintro rfl
    contradiction
  have positive : 0 < enc.data.size := by change 0 < enc.size; omega
  have first : enc[0]'positive = 4 := by
    rw [Array.getElem?_eq_getElem positive] at tag
    exact Option.some.inj tag
  have atZero : enc.data[0]'positive = 4 := first
  have raw : Points.decodePoint Hpke.domain (fun _ => none) enc =
      (if Curve.onCurve Hpke.domain q then some q else none) := by
    simp [Points.decodePoint,single,size,width,atZero,q,left,right]
  have cofactor : (Hpke.domain.h == 1) = true := by decide
  have same : pt = q := by
    by_cases onPoint : Curve.onCurve Hpke.domain q
    · simpa [Points.decodePublicKey,raw,onPoint,q,cofactor] using ok.symm
    · simp [Points.decodePublicKey,raw,onPoint] at ok
  rw [same]
  have xy (b : ByteArray) (len : b.size = 32) : Encoding.natToOctets 32 (Encoding.octetsToNat b) = b := by
    simpa only [len] using P256.Proofs.SecretKeyFromBytes.Encoding.natToOctets_octetsToNat b
  have xpos : left.size = 32 := by simp [left,ByteArray.size_extract,size]
  have ypos : right.size = 32 := by simp [right,ByteArray.size_extract,size]
  have head : enc.extract 0 1 = ⟨#[4]⟩ := by
    rw [ByteArray.extract_add_one (show 0+1 ≤ enc.size by omega),first]; rfl
  change (⟨#[4]⟩ : ByteArray) ++ Encoding.natToOctets _ (Encoding.octetsToNat left) ++
    Encoding.natToOctets _ (Encoding.octetsToNat right) = enc
  rw [width,xy left xpos,xy right ypos,←head]
  calc
    _ = enc.extract 0 65 := by
      unfold left right
      rw [ByteArray.extract_append_extract]
      change enc.extract 0 33 ++ enc.extract 33 65 = enc.extract 0 65
      exact ByteArray.extract_append_extract
    _ = enc := by rw [←size,ByteArray.extract_zero_size]

/-- The successful decoder return that supplied the 65 bytes at the given address. -/
def CopiedPeerAt (h : List Edge) (s : KernelState) (addr : Nat) : Prop :=
  ValidatorSite.peer.Copied h s addr

/-- A successful decoder return, followed by the gate's copy into ECDH's peer buffer. -/
def CopiedPeer (h : List Edge) (s : KernelState) : Prop := CopiedPeerAt h s 0x447a50

theorem CopiedPeerAt.append {h s addr} (origin : CopiedPeerAt h s addr) (suffix : List Edge)
    {u dst} (keep : ∀ b : ByteArray, b.size = 65 → bytesAt s addr b → bytesAt u dst b) :
    CopiedPeerAt (h ++ suffix) u dst := ValidatorSite.Copied.append (k := .peer) origin suffix keep

/-- `CopiedPeer.accepted` from the decoder setup at the prefixes of this history. -/
theorem CopiedPeer.accepted_on {h s w} (cut : CopiedPeer h s) (decoder : AtCallOn h sec1Op)
    (image : ImageCertificate .p256) (inv : Invariant installed h s w) :
    ∃ enc, enc.size = 65 ∧ bytesAt s 0x447a50 enc ∧ (Points.decodePublicKey Hpke.domain (fun _ => none) enc).isSome := by
  obtain ⟨pre,call,body,first,tail,rfl,site,issued,entry,inside,returned,success,copy⟩ := cut
  obtain ⟨cursor,atReturn⟩ := inv.prefix (pre ++ call :: body).length first (by simp)
  have prior : Invariant installed (pre ++ call :: body) first.before cursor := by simpa only [List.take_left] using atReturn
  obtain ⟨old,atCall⟩ := prior.prefix pre.length call (by simp)
  have before : Invariant installed pre call.before old := by simpa using atCall
  have pc : call.before.RIP.toNat ∈ sec1Op.sites := by rw [site]; decide
  have setup : SetupAt sec1Op pre := decoder.1 (rest := call :: body ++ first :: tail) (by simp)
  obtain ⟨enc,observed⟩ := (setup before.reached before pc issued entry).2.1
  have result := AtCall.resultOfHistory_at .sec1 setup decoder.2 prior pc issued entry inside returned image enc observed
  change p256Result _ _ ((Points.decodePublicKey Hpke.domain (fun _ => none) enc).map _) at result
  cases validated : Points.decodePublicKey Hpke.domain (fun _ => none) enc with
  | none => simp only [validated,Option.map_none,p256Result] at result; exact (result success).elim
  | some point =>
    simp only [validated,Option.map_some,p256Result,sec1_reencode observed.2.1 observed.2.2 validated] at result
    exact ⟨enc,observed.2.1,copy enc observed.2.1 result.2.2,by simp [validated]⟩

end ProvableZdr.Gate.Proof.CallSetup
