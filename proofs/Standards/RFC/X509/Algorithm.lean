import Standards.ITU.X690

/-!
# Algorithm identifiers and subject public key information

`AlgorithmIdentifier` (RFC 5280 §4.1.1.2) and `SubjectPublicKeyInfo` (§§4.1, 4.1.2.7), from the
module PKIX1Explicit88 of Appendix A.1 (`DEFINITIONS EXPLICIT TAGS`):

```text
AlgorithmIdentifier  ::=  SEQUENCE  {
     algorithm               OBJECT IDENTIFIER,
     parameters              ANY DEFINED BY algorithm OPTIONAL  }
                                -- contains a value of the type
                                -- registered for use with the
                                -- algorithm object identifier value

SubjectPublicKeyInfo  ::=  SEQUENCE  {
     algorithm            AlgorithmIdentifier,
     subjectPublicKey     BIT STRING  }
```

Neither has a tagged component, so the module's tagging default does not apply. §4.1.1.2: "The
OBJECT IDENTIFIER component identifies the algorithm (such as DSA with SHA-1). The contents of the
optional parameters field will vary according to the algorithm identified." §4.1.2.7: the field
"is used to carry the public key and identify the algorithm with which the key is used"; the
algorithms and the encodings of their keys and parameters are those of RFC 3279, RFC 4055 and
RFC 4491, which these modules do not model.

Source: https://www.rfc-editor.org/rfc/rfc5280.html. Vendored; see gateway/crypto/.
Licence: RFC 5280 is subject to IETF Trust Legal Provisions (code components, including ASN.1 modules, under the Revised BSD License); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.RFC.X509

open ITU X680 X690

/--
An `AlgorithmIdentifier` value (§4.1.1.2): the algorithm's object identifier, and the OPTIONAL
`parameters` (X.680 §25.11), `none` when omitted. A present `parameters` is the value of the open
type `ANY DEFINED BY algorithm` (`Standards.RFC.X509`), held as its encoding with whatever
tag it has (X.690 §§8.1.2.7, 8.15). For example RSA keys carry the NULL value and SHA-256 with
ECDSA none at all.
-/
structure AlgorithmIdentifier where
  algorithm : ObjectIdentifier
  parameters : Option Encoding
  deriving DecidableEq, Repr

namespace AlgorithmIdentifier

/--
The constraints of the type: `algorithm` is an object identifier value
(`X660.IsObjectIdentifier`), and a present `parameters` is well-formed DER
(`X690.Encoding.IsWellFormedDER`). That it is "a value of the type registered for use with the
algorithm object identifier value" (Appendix A.1) is not checked: the open type is not interpreted
(`Standards.RFC.X509`).
-/
def Valid (value : AlgorithmIdentifier) : Prop :=
  X660.IsObjectIdentifier value.algorithm ∧
    ∀ parameters ∈ value.parameters, parameters.IsWellFormedDER

instance : DecidablePred Valid := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/--
The DER encoding: a sequence of the `algorithm` object identifier and, when present, the encoding
of `parameters` (X.690 §§8.9, 8.15, 8.19). For example SHA-256, `{2 16 840 1 101 3 4 2 1}`, without
parameters is `30 0B 06 09 60 86 48 01 65 03 04 02 01`.
-/
def encode (value : AlgorithmIdentifier) : Encoding :=
  sequence (objectIdentifier value.algorithm :: optionalComponent id value.parameters)

/-- The value whose DER encoding is `encoding`, or `none` -/
def decode? (encoding : Encoding) : Option AlgorithmIdentifier := do
  let components ← constructedComponents? Tag.sequence encoding
  let value ← match components with
    | [algorithm] => do pure ⟨← objectIdentifierOf? algorithm, none⟩
    | [algorithm, parameters] => do pure ⟨← objectIdentifierOf? algorithm, some parameters⟩
    | _ => none
  checked encode Valid encoding value

end AlgorithmIdentifier

/--
A `SubjectPublicKeyInfo` value (§§4.1, 4.1.2.7): the algorithm with which the key is used and the
`subjectPublicKey` bitstring, leading bit first. Keys are usually a whole number of octets, the
bitstring `X680.BitString.ofOctets` of them; for RSA, for example, they are the DER encoding of an
`RSAPublicKey` (RFC 3279 §2.3.1).
-/
structure SubjectPublicKeyInfo where
  algorithm : AlgorithmIdentifier
  subjectPublicKey : BitString
  deriving DecidableEq, Repr

namespace SubjectPublicKeyInfo

/-- The constraints of the type: those of the algorithm identifier (`AlgorithmIdentifier.Valid`) -/
def Valid (value : SubjectPublicKeyInfo) : Prop :=
  value.algorithm.Valid

instance : DecidablePred Valid := fun value =>
  inferInstanceAs (Decidable value.algorithm.Valid)

/--
The DER encoding: a sequence of the algorithm identifier and the subject public key as a bitstring
(X.690 §§8.6, 8.9), primitive with no unused bit set (X.690 §§10.2, 11.2.1). The bitstring has no
`NamedBitList`, so trailing 0 bits are kept.
-/
def encode (value : SubjectPublicKeyInfo) : Encoding :=
  sequence [value.algorithm.encode, bitString value.subjectPublicKey]

/-- The value whose DER encoding is `encoding`, or `none` -/
def decode? (encoding : Encoding) : Option SubjectPublicKeyInfo := do
  let components ← constructedComponents? Tag.sequence encoding
  let value ← match components with
    | [algorithm, key] =>
      do pure ⟨← AlgorithmIdentifier.decode? algorithm, ← bitStringOf? key⟩
    | _ => none
  checked encode Valid encoding value

end SubjectPublicKeyInfo

end Standards.RFC.X509
