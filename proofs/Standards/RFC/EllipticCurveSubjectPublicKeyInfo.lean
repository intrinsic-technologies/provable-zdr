import Standards.RFC.X509.Algorithm
import Standards.SECG.ECC.Points

/-!
# Elliptic curve subject public key information

The elliptic curve public keys of RFC 5480 in a `SubjectPublicKeyInfo` (RFC 5280 §4.1.2.7,
`Standards.RFC.X509`), from §2 and the module PKIX1Algorithms2008 of Appendix A
(`DEFINITIONS EXPLICIT TAGS`, though no type here has a tagged component):

```text
id-ecPublicKey OBJECT IDENTIFIER ::= {
  iso(1) member-body(2) us(840) ansi-X9-62(10045) keyType(2) 1 }

ECParameters ::= CHOICE {
  namedCurve         OBJECT IDENTIFIER
  -- implicitCurve   NULL
  -- specifiedCurve  SpecifiedECDomain
}

ECPoint ::= OCTET STRING
```

* the algorithm identifiers `id-ecPublicKey` (§2.1.1), `id-ecDH` and `id-ecMQV` (§2.1.2), whose
  parameters "MUST always be present" and are an `ECParameters`;
* `ECParameters` with its one permitted choice, `namedCurve` (§2.1.1: "implicitCurve and
  specifiedCurve MUST NOT be used in PKIX"), generic over the curve's object identifier, and the
  fifteen named curves of §2.1.1.1;
* the `ECPoint`, an octet string holding a SEC 1 point encoding (SEC 1 v2.0 §2.3.3,
  `Standards.SECG.ECC.Points`), mapped bit for bit to the `subjectPublicKey` bitstring (§2.2), and
  the §2.2 rule on its first octet;
* the ECDSA signature algorithm identifiers of Appendix A, whose parameters are absent.

Key usage (§3), the `SMIMECapabilities` and the ECC algorithms other than ECDSA's signature
identifiers are not modelled.

Source: https://www.rfc-editor.org/rfc/rfc5480.html
Vendored; see gateway/crypto/.
Licence: RFC 5480 is subject to IETF Trust Legal Provisions (code components, including ASN.1 modules, under the Revised BSD License); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.RFC.EllipticCurveSubjectPublicKeyInfo

open ITU X680 X690

/-! ## Algorithm identifiers (§§2.1.1, 2.1.2) -/

/-- `id-ecPublicKey`, the unrestricted algorithm identifier (§2.1.1): `{1 2 840 10045 2 1}` -/
def idEcPublicKey : ObjectIdentifier := [1, 2, 840, 10045, 2, 1]

/-- `id-ecDH`, restricted to Elliptic Curve Diffie-Hellman (§2.1.2): `{1 3 132 1 12}` -/
def idEcDH : ObjectIdentifier := [1, 3, 132, 1, 12]

/-- `id-ecMQV`, restricted to Elliptic Curve Menezes-Qu-Vanstone (§2.1.2): `{1 3 132 1 13}` -/
def idEcMQV : ObjectIdentifier := [1, 3, 132, 1, 13]

/-! ## Named curves (§2.1.1.1) -/

/-- `secp192r1` (P-192): `{1 2 840 10045 3 1 1}` -/
def secp192r1 : ObjectIdentifier := [1, 2, 840, 10045, 3, 1, 1]

/-- `sect163k1`: `{1 3 132 0 1}` -/
def sect163k1 : ObjectIdentifier := [1, 3, 132, 0, 1]

/-- `sect163r2`: `{1 3 132 0 15}` -/
def sect163r2 : ObjectIdentifier := [1, 3, 132, 0, 15]

/-- `secp224r1` (P-224): `{1 3 132 0 33}` -/
def secp224r1 : ObjectIdentifier := [1, 3, 132, 0, 33]

/-- `sect233k1`: `{1 3 132 0 26}` -/
def sect233k1 : ObjectIdentifier := [1, 3, 132, 0, 26]

/-- `sect233r1`: `{1 3 132 0 27}` -/
def sect233r1 : ObjectIdentifier := [1, 3, 132, 0, 27]

/-- `secp256r1` (P-256): `{1 2 840 10045 3 1 7}` -/
def secp256r1 : ObjectIdentifier := [1, 2, 840, 10045, 3, 1, 7]

/-- `sect283k1`: `{1 3 132 0 16}` -/
def sect283k1 : ObjectIdentifier := [1, 3, 132, 0, 16]

/-- `sect283r1`: `{1 3 132 0 17}` -/
def sect283r1 : ObjectIdentifier := [1, 3, 132, 0, 17]

/-- `secp384r1` (P-384): `{1 3 132 0 34}` -/
def secp384r1 : ObjectIdentifier := [1, 3, 132, 0, 34]

/-- `sect409k1`: `{1 3 132 0 36}` -/
def sect409k1 : ObjectIdentifier := [1, 3, 132, 0, 36]

/-- `sect409r1`: `{1 3 132 0 37}` -/
def sect409r1 : ObjectIdentifier := [1, 3, 132, 0, 37]

/-- `secp521r1` (P-521): `{1 3 132 0 35}` -/
def secp521r1 : ObjectIdentifier := [1, 3, 132, 0, 35]

/-- `sect571k1`: `{1 3 132 0 38}` -/
def sect571k1 : ObjectIdentifier := [1, 3, 132, 0, 38]

/-- `sect571r1`: `{1 3 132 0 39}` -/
def sect571r1 : ObjectIdentifier := [1, 3, 132, 0, 39]

/-- The fifteen NIST-recommended curves of §2.1.1.1, in the order the section lists them -/
def namedCurves : List ObjectIdentifier :=
  [secp192r1, sect163k1, sect163r2, secp224r1, sect233k1, sect233r1, secp256r1, sect283k1,
    sect283r1, secp384r1, sect409k1, sect409r1, secp521r1, sect571k1, sect571r1]

/-! ## Domain parameters (§2.1.1) -/

/--
An `ECParameters` value (§2.1.1): only the `namedCurve` choice, an object identifier that
"identifies all the required values for a particular set of elliptic curve domain parameters".
`implicitCurve` and `specifiedCurve` "MUST NOT be used", so they have no constructor. The curve is
any object identifier; `namedCurves` are those §2.1.1.1 publishes, and "Other documents can
publish other name curve identifiers".
-/
inductive ECParameters where
  | namedCurve (curve : ObjectIdentifier)
  deriving DecidableEq, Repr

namespace ECParameters

/-- The constraints of the type: the curve is an object identifier value -/
def Valid : ECParameters → Prop
  | .namedCurve curve => X660.IsObjectIdentifier curve

instance : DecidablePred Valid
  | .namedCurve curve => inferInstanceAs (Decidable (X660.IsObjectIdentifier curve))

/--
The DER encoding: a CHOICE value is encoded as its chosen alternative (X.690 §8.13), here the
object identifier (§8.19). For example `secp521r1` is `06 05 2B 81 04 00 23`.
-/
def encode : ECParameters → Encoding
  | .namedCurve curve => objectIdentifier curve

/-- The value whose DER encoding is `encoding`, or `none` -/
def decode? (encoding : Encoding) : Option ECParameters := do
  let curve ← objectIdentifierOf? encoding
  checked encode Valid encoding (.namedCurve curve)

end ECParameters

/--
The algorithm identifier of an elliptic curve public key on `curve` with algorithm `algorithm`,
`id-ecPublicKey` for an unrestricted key (§2.1.1) or `id-ecDH` or `id-ecMQV` for a restricted one
(§2.1.2), whose parameters "MUST always be present": the `namedCurve` of `curve`
-/
def keyAlgorithm (algorithm curve : ObjectIdentifier) : X509.AlgorithmIdentifier :=
  ⟨algorithm, some (ECParameters.namedCurve curve).encode⟩

/--
The curve of a key's algorithm identifier with algorithm `algorithm`, or `none`: its object
identifier is `algorithm` and its parameters are present and decode as an `ECParameters` (§2.1.1:
the parameter "MUST always be present"; §2.1.2 for the restricted algorithms)
-/
def keyCurve? (algorithm : ObjectIdentifier) (identifier : X509.AlgorithmIdentifier) :
    Option ObjectIdentifier := do
  if identifier.algorithm ≠ algorithm then none
  let .namedCurve curve ← identifier.parameters.bind ECParameters.decode?
  some curve

/-! ## Subject public key (§2.2) -/

/--
The `subjectPublicKey` bitstring of an `ECPoint` octet string (§2.2): "the most significant bit of
the OCTET STRING value becomes the most significant bit of the BIT STRING value, and so on"
-/
def subjectPublicKey (point : ByteArray) : BitString :=
  BitString.ofOctets point

/--
The `ECPoint` octet string that a `subjectPublicKey` bitstring holds, the inverse of
`subjectPublicKey`, or `none` for a bitstring that is not a whole number of octets
-/
def ecPoint? (bits : BitString) : Option ByteArray :=
  let octets := (bitStringOctets bits).toByteArray
  if bits.length % 8 = 0 then some octets else none

/--
The first octet of an `ECPoint` is one §2.2 allows: `04` for the uncompressed form, which
implementations "MUST support", or `02` or `03` for the compressed form, which they "MAY
support" (SEC 1 v2.0 §2.3.3). "The public key MUST be rejected if any other value is included in
the first octet", so the hybrid form, which "MUST NOT be used", and the one-octet encoding `00`
of the point at infinity are excluded.
-/
def HasPermittedForm (point : ByteArray) : Prop :=
  point.data[0]? = some 4 ∨ point.data[0]? = some 2 ∨ point.data[0]? = some 3

instance (point : ByteArray) : Decidable (HasPermittedForm point) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/--
The `SubjectPublicKeyInfo` of an elliptic curve public key (§2): the algorithm identifier
`keyAlgorithm algorithm curve` and the `ECPoint` `point` as its `subjectPublicKey`
-/
def subjectPublicKeyInfo (algorithm curve : ObjectIdentifier) (point : ByteArray) :
    X509.SubjectPublicKeyInfo :=
  ⟨keyAlgorithm algorithm curve, subjectPublicKey point⟩

/--
The curve and `ECPoint` of a `SubjectPublicKeyInfo` with algorithm `algorithm`, or `none`: the
algorithm identifier names `algorithm` with an `ECParameters` (`keyCurve?`), and the
`subjectPublicKey` holds a whole number of octets (`ecPoint?`). The point is returned as it is;
`HasPermittedForm` and `pointOf?` check it.
-/
def keyOf? (algorithm : ObjectIdentifier) (info : X509.SubjectPublicKeyInfo) :
    Option (ObjectIdentifier × ByteArray) := do
  some (← keyCurve? algorithm info.algorithm, ← ecPoint? info.subjectPublicKey)

/--
The prime-field curve point of an `ECPoint` on the curve `domain`, as §2.2 requires: its first
octet is permitted (`HasPermittedForm`), and the octets are a SEC 1 point encoding on the curve
(SEC 1 v2.0 §2.3.4, `Points.decodePoint`, whose `sqrtMod` decompresses the compressed form)
-/
def pointOf? (domain : SECG.ECC.Curve.Domain) (sqrtMod : Nat → Option Nat) (point : ByteArray) :
    Option SECG.ECC.Curve.Point :=
  if HasPermittedForm point then SECG.ECC.Points.decodePoint domain sqrtMod point else none

/-! ## ECDSA signature algorithm identifiers (Appendix A) -/

/-- `ecdsa-with-SHA1`: `{1 2 840 10045 4 1}` -/
def ecdsaWithSHA1 : ObjectIdentifier := [1, 2, 840, 10045, 4, 1]

/-- `ecdsa-with-SHA224`: `{1 2 840 10045 4 3 1}` -/
def ecdsaWithSHA224 : ObjectIdentifier := [1, 2, 840, 10045, 4, 3, 1]

/-- `ecdsa-with-SHA256`: `{1 2 840 10045 4 3 2}` -/
def ecdsaWithSHA256 : ObjectIdentifier := [1, 2, 840, 10045, 4, 3, 2]

/-- `ecdsa-with-SHA384`: `{1 2 840 10045 4 3 3}` -/
def ecdsaWithSHA384 : ObjectIdentifier := [1, 2, 840, 10045, 4, 3, 3]

/-- `ecdsa-with-SHA512`: `{1 2 840 10045 4 3 4}` -/
def ecdsaWithSHA512 : ObjectIdentifier := [1, 2, 840, 10045, 4, 3, 4]

/--
The algorithm identifier of an ECDSA signature algorithm (Appendix A, "Parameters are ABSENT"):
the object identifier with no parameters
-/
def signatureAlgorithm (algorithm : ObjectIdentifier) : X509.AlgorithmIdentifier :=
  ⟨algorithm, none⟩

end Standards.RFC.EllipticCurveSubjectPublicKeyInfo
