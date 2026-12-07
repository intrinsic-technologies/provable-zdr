import Standards.ITU.X690.Primitive
import Standards.ITU.X690.ObjectIdentifier
import Standards.ITU.X690.CharacterStrings
import Standards.ITU.X690.Time

/-!
# Well-formed DER of a value of unknown type

The value of an open type is "the complete encoding herein specified for the value considered as
being of that other type" (X.690 (02/2021) §8.15), and a model that does not know that type keeps
it as an `Encoding`. `Encoding.IsWellFormedDER` states what can be checked without the type: that
the encoding is the DER encoding of a value of some type built from the universal types and tags.

It checks, at every depth:

* the contents are fewer than `256 ^ 126` octets (`HasLengthOctets`), so the encoding has
  definite length octets; nested encodings are read with `Encoding.decodeAll?`, which accepts only
  minimal identifier octets (§8.1.2) and minimal definite lengths (§10.1) and requires the
  contents of a constructed encoding to be exactly a concatenation of encodings, with no octets
  left over;
* a universal tag is assigned to a type (X.680 Table 1): UNIVERSAL 0 (which would be the
  end-of-contents octets, §8.1.5), 15 and 37 onwards are rejected;
* a universal tag has the form DER requires of its type (`universalForm`): constructed for
  EXTERNAL and INSTANCE OF, EMBEDDED PDV, SEQUENCE, SEQUENCE OF, SET, SET OF and CHARACTER STRING
  (§§8.9.1, 8.10.1, 8.11.1, 8.12.1, 8.16–8.18, 8.24), primitive for every other type, including
  the bitstring, octetstring and restricted character string types and the useful types defined
  from them (§10.2, §8.25);
* the contents of a primitive universal encoding meet the DER rules of the types this model
  encodes (`universalPrimitiveContentsOK`): BOOLEAN, INTEGER, ENUMERATED, BIT STRING, NULL,
  OBJECT IDENTIFIER, RELATIVE-OID, UTF8String, NumericString, PrintableString, IA5String,
  VisibleString, UniversalString, BMPString, UTCTime and GeneralizedTime.

It does not check:

* the contents of OCTET STRING (any octets are a value), of the other primitive universal types
  (ObjectDescriptor, REAL, TIME, TeletexString, VideotexString, GraphicString, GeneralString, DATE,
  TIME-OF-DAY, DATE-TIME, DURATION and the OID-IRI types), or the components of EXTERNAL, EMBEDDED
  PDV and CHARACTER STRING beyond their structure;
* anything that needs the type definition: which components a SEQUENCE has and in which order,
  the order of SET components (§10.3) and SET OF elements (§11.6), DEFAULT omission (§11.5),
  trailing 0 bits of a bitstring with a `NamedBitList` (§11.2.2), and the restrictions the
  character string modules leave out;
* the contents of an application, context-specific or private encoding, primitive or
  constructed: such a tag may be implicit over any type, so a primitive one is read as an
  implicitly tagged octet string, and a constructed one only has its components checked.

So every DER encoding of a value of such a type is well formed, but a well-formed encoding is not
necessarily the DER encoding of a value of the type the application expects.

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/--
The form DER requires of the universal type with tag number `number`: `some true` for
constructed, `some false` for primitive, `none` for a number no type has (X.680 Table 1:
UNIVERSAL 0 is reserved for the encoding rules, 15 and 37 onwards for future editions)
-/
def universalForm (number : Nat) : Option Bool :=
  match number with
  | 0 | 15 => none
  | 8 | 11 | 16 | 17 | 29 => some true
  | number => if number ≤ 36 then some false else none

/--
The contents octets of a primitive encoding with the universal tag `number` meet the DER rules
of its type, for the types whose contents this model checks; `true` for the other types
(see the module documentation)
-/
def universalPrimitiveContentsOK (number : Nat) (contents : ByteArray) : Bool :=
  match number with
  | 1 => (booleanValue? contents).isSome
  | 2 | 10 => decide (IsIntegerContents contents)
  | 3 => decide (IsBitStringContents contents)
  | 5 => contents.size == 0
  | 6 => decide (IsObjectIdentifierContents contents)
  | 12 => (utf8StringValue? contents).isSome
  | 13 => decide (IsRelativeOidContents contents)
  | 18 => (numericStringValue? contents).isSome
  | 19 => (printableStringValue? contents).isSome
  | 22 => (ia5StringValue? contents).isSome
  | 23 => (utcTimeValue? contents).isSome
  | 24 => (generalizedTimeValue? contents).isSome
  | 26 => (visibleStringValue? contents).isSome
  | 28 => (universalStringValue? contents).isSome
  | 30 => (bmpStringValue? contents).isSome
  | _ => true

namespace Encoding

/--
The checks of the module documentation on `encoding` and, within `fuel` levels of nesting, on the
encodings in its contents; `false` when the fuel runs out
-/
def isWellFormedDERWithin : Nat → Encoding → Bool
  | 0, _ => false
  | fuel + 1, encoding =>
    let components : Bool :=
      match decodeAll? encoding.contents with
      | some parts => parts.all (isWellFormedDERWithin fuel)
      | none => false
    decide (HasLengthOctets encoding.contents.size) &&
      match encoding.tag.tagClass with
      | .universal =>
        universalForm encoding.tag.number == some encoding.constructed &&
          if encoding.constructed then components
          else universalPrimitiveContentsOK encoding.tag.number encoding.contents
      | _ => if encoding.constructed then components else true

/--
`encoding` is a well-formed DER encoding of a value whose type is not known (see the module
documentation). Each nested encoding has at least two octets fewer contents than the one holding
it, so `contents.size + 1` levels reach every nested encoding.
-/
def isWellFormedDER (encoding : Encoding) : Bool :=
  isWellFormedDERWithin (encoding.contents.size + 1) encoding

/-- `encoding` is a well-formed DER encoding of a value whose type is not known -/
def IsWellFormedDER (encoding : Encoding) : Prop :=
  encoding.isWellFormedDER = true

instance (encoding : Encoding) : Decidable encoding.IsWellFormedDER :=
  inferInstanceAs (Decidable (_ = true))

end Encoding

/--
`bytes` are exactly one well-formed DER encoding, with no octets before or after it
(`Encoding.decode?`, `Encoding.IsWellFormedDER`)
-/
def isWellFormedDEROctets (bytes : ByteArray) : Bool :=
  match Encoding.decode? bytes with
  | some encoding => encoding.isWellFormedDER
  | none => false

/-- `bytes` are exactly one well-formed DER encoding of a value whose type is not known -/
def IsWellFormedDEROctets (bytes : ByteArray) : Prop :=
  isWellFormedDEROctets bytes = true

instance (bytes : ByteArray) : Decidable (IsWellFormedDEROctets bytes) :=
  inferInstanceAs (Decidable (_ = true))

end Standards.ITU.X690
