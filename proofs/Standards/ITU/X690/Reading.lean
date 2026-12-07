import Standards.ITU.X690.Primitive
import Standards.ITU.X690.ObjectIdentifier
import Standards.ITU.X690.CharacterStrings

/-!
# Reading encodings as values

Generic readers of the `Encoding` model, on which decoders of ASN.1 types build, and the predicate
that octets are the DER encoding of a value. They know no type definition: the caller supplies the
tags, the encoder and the constraints of the type.

DER admits no alternative encodings (X.690 (02/2021) §7.4), so, as in the rest of this model
(`Standards.ITU.X690.Encoding`, "Decoding"), the encoder is the specification:

* `IsDEREncoding` says octets are the DER encoding of a value by encoding the value and comparing
  (clause 10, §11), given the type's encoder and the constraints its Lean values must satisfy;
* `checked` returns a value only if it satisfies those constraints and encodes back to the
  encoding read, so a decoder that ends with it returns, when it returns a value, a valid value
  whose DER encoding is its input; `decodeOctets?` applies such a decoder to the single encoding
  that octets consist of.

The readers select and convert, and check DER only as far as the contents readers they use do:

* `primitiveContents?` and `constructedComponents?` give the contents octets or the component
  encodings of an encoding with a given tag and form;
* `explicitInner?` and `implicitInner?` read through explicit (§8.14.3) and implicit (§8.14.4)
  tagging;
* `booleanOf?`, `integerOf?`, `naturalOf?`, `enumeratedOf?`, `octetStringOf?`, `bitStringOf?`,
  `objectIdentifierOf?` and `ia5StringOf?` read encodings of universal types (§§8.2–8.4, 8.6,
  8.7, 8.19, 8.23.5, with §10.2) through the contents readers of the other modules;
* `optionalHead?` reads an OPTIONAL or DEFAULT component at the head of the components of a
  sequence (X.680 §25.11, X.690 §8.9.2).

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/--
`octets` are the DER encoding of `value`, a value of an ASN.1 type whose values in Lean satisfy
`valid` and whose DER encoder is `encode`: the value satisfies `valid`, its contents octets have
definite-form length octets (`X690.HasLengthOctets`, which bounds every nested encoding too), and
`octets` are its complete encoding. DER gives each value one encoding (X.690 clause 10, §11), so
this is the encoder compared with the octets.
-/
def IsDEREncoding {α : Type} (encode : α → Encoding) (valid : α → Prop) (octets : ByteArray)
    (value : α) : Prop :=
  valid value ∧ HasLengthOctets (encode value).contents.size ∧ octets = (encode value).octets

instance {α : Type} (encode : α → Encoding) (valid : α → Prop) [DecidablePred valid]
    (octets : ByteArray) (value : α) : Decidable (IsDEREncoding encode valid octets value) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The value that `decode` reads from the single encoding `octets` consists of, or `none` -/
def decodeOctets? {α : Type} (decode : Encoding → Option α) (octets : ByteArray) : Option α :=
  (Encoding.decode? octets).bind decode

/--
`value` when it satisfies `valid` and `encode` gives `encoding` back, and otherwise `none`: the
last step of a decoder built on these readers, which makes a `some` result a valid value whose DER
encoding is `encoding`
-/
def checked {α : Type} (encode : α → Encoding) (valid : α → Prop) [DecidablePred valid]
    (encoding : Encoding) (value : α) : Option α :=
  if valid value ∧ encode value = encoding then some value else none

/-! ## Reading encodings -/

/-- The contents octets of a primitive encoding with tag `tag`, or `none` -/
def primitiveContents? (tag : Tag) (encoding : Encoding) : Option ByteArray :=
  if encoding.tag = tag ∧ encoding.constructed = false then some encoding.contents else none

/-- The component encodings of a constructed encoding with tag `tag`, or `none` -/
def constructedComponents? (tag : Tag) (encoding : Encoding) : Option (List Encoding) :=
  if encoding.tag = tag then encoding.components? else none

/--
The encoding inside an explicitly tagged encoding with tag `tag`: constructed, with the complete
encoding of one value as its contents octets (X.690 §8.14.3), or `none`
-/
def explicitInner? (tag : Tag) (encoding : Encoding) : Option Encoding :=
  match constructedComponents? tag encoding with
  | some [inner] => some inner
  | _ => none

/--
The encoding of the underlying type of an implicitly tagged encoding with tag `tag`, whose own tag
is `base`: the tag replaced back, the form and contents octets unchanged (X.690 §8.14.4), or
`none` if the encoding does not have tag `tag`
-/
def implicitInner? (tag base : Tag) (encoding : Encoding) : Option Encoding :=
  if encoding.tag = tag then some { encoding with tag := base } else none

/-- The boolean value of an encoding of BOOLEAN, or `none` -/
def booleanOf? (encoding : Encoding) : Option Bool :=
  (primitiveContents? Tag.boolean encoding).bind booleanValue?

/-- The integer value of an encoding of INTEGER, or `none` -/
def integerOf? (encoding : Encoding) : Option Int :=
  (primitiveContents? Tag.integer encoding).bind integerValue?

/-- The value of an encoding of `INTEGER (0..MAX)`, or `none` for a negative value -/
def naturalOf? (encoding : Encoding) : Option Nat := do
  let value ← integerOf? encoding
  if 0 ≤ value then some value.toNat else none

/-- The associated integer of an encoding of an ENUMERATED type (X.690 §8.4), or `none` -/
def enumeratedOf? (encoding : Encoding) : Option Int :=
  (primitiveContents? Tag.enumerated encoding).bind integerValue?

/-- The octets of a primitive encoding of OCTET STRING, as DER requires (X.690 §10.2), or `none` -/
def octetStringOf? (encoding : Encoding) : Option ByteArray :=
  primitiveContents? Tag.octetString encoding

/-- The bits of a primitive encoding of BIT STRING (X.690 §§8.6.2, 10.2, 11.2.1), or `none` -/
def bitStringOf? (encoding : Encoding) : Option BitString :=
  (primitiveContents? Tag.bitString encoding).bind bitStringValue?

/-- The value of an encoding of OBJECT IDENTIFIER (X.690 §8.19), or `none` -/
def objectIdentifierOf? (encoding : Encoding) : Option ObjectIdentifier :=
  (primitiveContents? Tag.objectIdentifier encoding).bind objectIdentifierValue?

/-- The value of an encoding of IA5String (X.690 §8.23.5), or `none` -/
def ia5StringOf? (encoding : Encoding) : Option String :=
  (primitiveContents? Tag.ia5String encoding).bind ia5StringValue?

/--
The value of an OPTIONAL or DEFAULT component with tag `tag` at the head of `components`, read by
`decode`, and the components after it; `none` for the value when the head has another tag or there
is no head (X.680 §25.11, the components of a sequence being in the order of the type, X.690
§8.9.2). The result is `none` when the head has the tag but `decode` rejects it.
-/
def optionalHead? {α : Type} (tag : Tag) (decode : Encoding → Option α) :
    List Encoding → Option (Option α × List Encoding)
  | first :: rest =>
    if first.tag = tag then (decode first).map fun value => (some value, rest)
    else some (none, first :: rest)
  | [] => some (none, [])

end Standards.ITU.X690
