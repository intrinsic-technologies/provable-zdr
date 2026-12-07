import Standards.ITU.X690.Encoding
import Standards.ITU.X690.Primitive

/-!
# Sequence, set, choice, tagged and open type values

The DER encodings of constructed values (X.690 (02/2021) §§8.9–8.15), with the orders DER fixes
for set and set-of values (§§10.3, 11.6) and the omission of DEFAULT components (§11.5).

A sequence or set value is encoded from the encodings of its components, which the caller builds
with the other encoders. `optionalComponent` and `defaultComponent` give the encodings of
OPTIONAL and DEFAULT components (X.680 §§25.11–25.12): none when omitted, one when present.

* A choice value is encoded as the value of the chosen alternative, with that alternative's tag
  (§8.13, §8.1.2.6), so it has no encoder of its own.
* The value of an open type is encoded as the value of the other type it is (§8.15), so it is an
  `Encoding`, whatever its tag (§8.1.2.7).

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/--
The DER encoding of a sequence value: constructed (§8.9.1) with tag UNIVERSAL 16, the contents
octets the complete encodings of the components present, in the order of the type definition
(§§8.9.2–8.9.3). A component equal to its DEFAULT value is absent (§11.5).
-/
def sequence (components : List Encoding) : Encoding :=
  Encoding.ofComponents Tag.sequence components

/--
The DER encoding of a sequence-of value: constructed (§8.10.1) with tag UNIVERSAL 16, the contents
octets the complete encodings of the elements, zero or more, in order (§§8.10.2–8.10.3)
-/
def sequenceOf (elements : List Encoding) : Encoding :=
  Encoding.ofComponents Tag.sequence elements

/-- Inserts `item` before the first element it is `le` to -/
def insertBy {α : Type} (le : α → α → Bool) (item : α) : List α → List α
  | [] => [item]
  | first :: rest => if le item first then item :: first :: rest else first :: insertBy le item rest

/-- Insertion sort by `le` -/
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | first :: rest => insertBy le first (sortBy le rest)

/--
The components of a set value are in the DER order: "The encodings of the component values of a
set value shall appear in an order determined by their tags as specified in 8.6 of Rec. ITU-T
X.680" (§10.3). The tags are those of the encodings, so an untagged choice component is placed by
the tag of its chosen alternative (§10.3 NOTE). The components of a set type have distinct tags
(X.680 §27.3), so the order is strict.
-/
def IsSetOrdered (components : List Encoding) : Prop :=
  (components.map (·.tag)).Pairwise Tag.CanonicalLT

instance (components : List Encoding) : Decidable (IsSetOrdered components) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

/--
The DER encoding of a set value: constructed (§8.11.1) with tag UNIVERSAL 17, the complete
encodings of the components present (§§8.11.2–8.11.3, 11.5) in the canonical order of their tags
(§10.3, `IsSetOrdered`)
-/
def set (components : List Encoding) : Encoding :=
  Encoding.ofComponents Tag.set
    (sortBy (fun first second => !decide (Tag.CanonicalLT second.tag first.tag)) components)

/--
`first` is at most `second` in the order of §11.6: compared octet by octet from the first, "with
the shorter components being padded at their trailing end with 0-octets"
-/
def paddedLE : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | first :: rest, [] => first == 0 && paddedLE rest []
  | first :: rest, first' :: rest' => first < first' || (first == first' && paddedLE rest rest')

/--
The elements of a set-of value are in the DER order: "The encodings of the component values of a
set-of value shall appear in ascending order, the encodings being compared as octet strings with
the shorter components being padded at their trailing end with 0-octets" (§11.6). Equal encodings
may repeat.
-/
def IsSetOfOrdered (elements : List Encoding) : Prop :=
  (elements.map (·.octets.data.toList)).Pairwise (fun first second => paddedLE first second)

instance (elements : List Encoding) : Decidable (IsSetOfOrdered elements) :=
  inferInstanceAs (Decidable (List.Pairwise _ _))

/--
The DER encoding of a set-of value: constructed (§8.12.1) with tag UNIVERSAL 17, the complete
encodings of the elements (§8.12.2) in ascending order (§11.6, `IsSetOfOrdered`)
-/
def setOf (elements : List Encoding) : Encoding :=
  Encoding.ofComponents Tag.set
    (sortBy (fun first second => paddedLE first.octets.data.toList second.octets.data.toList)
      elements)

/--
The encoding of a value of an explicitly tagged type `[tag] Type`: constructed, the contents
octets the complete encoding of the value of `Type` (§8.14.3). Tagging is explicit when the
notation writes `Tag EXPLICIT Type` (X.680 §31.2.7 a); when it writes `Tag Type`, with neither
IMPLICIT nor EXPLICIT, and the module's tagging default is EXPLICIT TAGS or empty (b); and when
it writes `Tag Type` in an IMPLICIT TAGS or AUTOMATIC TAGS module but `Type` is an untagged
choice, an untagged open type or an untagged DummyReference (c). IMPLICIT is not allowed for
those types (X.680 §31.2.9).
-/
def explicit (tag : Tag) (base : Encoding) : Encoding :=
  ⟨tag, true, base.octets⟩

/--
The encoding of a value of an implicitly tagged type `[tag] IMPLICIT Type`: the tag replaced,
constructed exactly when the base encoding is, and the same contents octets (§8.14.4)
-/
def implicit (tag : Tag) (base : Encoding) : Encoding :=
  { base with tag }

/--
The encodings of an OPTIONAL component: none when the value omits it (X.680 §25.11), its
encoding when present (§§8.9.2–8.9.3)
-/
def optionalComponent {α : Type} (encode : α → Encoding) : Option α → List Encoding
  | none => []
  | some value => [encode value]

/--
The encodings of a DEFAULT component in DER: none when the value equals the default (§11.5;
omitting it denotes the default, X.680 §25.12), otherwise its encoding. Values are compared
with `=`. For a bitstring type with a `NamedBitList`, values that differ only in trailing 0 bits
have the same encoding (X.680 §22.7, §11.2.2), so use `defaultNamedBitComponent` there, or trim
both values with `BitString.trimTrailingZeros` before calling this.
-/
def defaultComponent {α : Type} [DecidableEq α] (encode : α → Encoding) (default value : α) :
    List Encoding :=
  if value = default then [] else [encode value]

/--
The encodings of a DEFAULT component of a bitstring type with a `NamedBitList` in DER: none when
the value equals the default once both have their trailing 0 bits removed (§§11.2.2, 11.5; X.680
§22.7), otherwise its `namedBitString` encoding
-/
def defaultNamedBitComponent (default value : BitString) : List Encoding :=
  if value.trimTrailingZeros = default.trimTrailingZeros then [] else [namedBitString value]

end Standards.ITU.X690
