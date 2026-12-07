import Standards.ITU.X680.Tags

/-!
# Structure of an encoding

The identifier, length and contents octets of a data value (X.690 (02/2021) §8.1) under the
distinguished encoding rules (DER): the basic encoding of clause 8 "together with the following
restrictions and those also listed in clause 11" (clause 10).

## Representation

Octet strings are `ByteArray`s, first octet first, as in the other `Standards` models and in the
memory that crate statements read; `ByteArray.data` and `List.toByteArray` relate them to lists.
Bit 8 of an octet is its most significant bit (§6.2). `Encoding` is the encoding of one data
value without its length octets: its tag, whether it is constructed (§8.1.2.5), and its contents
octets. The encoders of the other X.690 modules
return an `Encoding`, so that implicit tagging replaces the tag (§8.14.4), explicit tagging nests
the complete encoding (§8.14.3), a sequence takes the encodings of its components (§8.9.2), and
the value of an open type is the encoding of the value of the other type (§8.15).
`Encoding.octets` is the complete encoding.

## Decoding

DER admits no alternative encodings (§7.4), so the encoders are the specification of decoding
too: octets are the DER encoding of a value `v` when they equal `(encode v).octets` for the
type's encoder and `v` is a value of the type. Where X.690 states a rule on contents octets
directly (for example §8.3.2), an `Is…Contents` predicate transcribes it. The `…?` decoders are
executable readings of the same rules, for tests and for statements that name a decoder. Each
decoder that can re-encodes its result and compares, so a `some` result is a value whose encoding
is the input by construction; that every encoding decodes is checked by the tests, not proved.

## Length

The definite form expresses fewer than `256 ^ 126` contents octets (§8.1.3.5 b, c), so only
those have DER length octets (`HasLengthOctets`). Every nested encoding lies in the contents
octets of the outermost one, so the bound on the outermost length covers them all.

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/-- The base-256 digits of `n`, most significant first, with no leading zero: `[]` for `0` -/
def base256Digits (n : Nat) : List UInt8 :=
  go n n []
where
  /-- Prepends the digits of `n` to `digits`; fuel `n` suffices -/
  go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, digits => digits
    | fuel + 1, n, digits =>
      if n = 0 then digits else go fuel (n / 256) (UInt8.ofNat (n % 256) :: digits)

/--
`n` in base 128 in the fewest octets, most significant first, with bit 8 set on every octet but
the last: the subsequent octets of a high tag number (§8.1.2.4.2) and the encoding of a
subidentifier (§8.19.2). `0` is the single octet `00`, and no other result starts with `80`.
-/
def base128Octets (n : Nat) : List UInt8 :=
  go n (n / 128) [UInt8.ofNat (n % 128)]
where
  /-- Prepends the higher digits of `n`, each with bit 8 set, to `octets`; fuel `n` suffices -/
  go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, octets => octets
    | fuel + 1, n, octets =>
      if n = 0 then octets else go fuel (n / 128) (UInt8.ofNat (n % 128 + 128) :: octets)

/-- The concatenation of `parts`, in order -/
def concat (parts : List ByteArray) : ByteArray :=
  parts.foldr (· ++ ·) .empty

/-! ## Identifier octets (§8.1.2) -/

/--
Bits 8 and 7 of the leading identifier octet for each class (§8.1.2.2 a, Table 1). Read as a
number from 0 to 3 they are `X680.Tag.classRank`, since Table 1 lists the classes in the
canonical order of X.680 §8.6.
-/
def classBits : TagClass → UInt8
  | .universal => 0x00
  | .application => 0x40
  | .contextSpecific => 0x80
  | .private => 0xC0

/--
The identifier octets of `tag`, with bit 6 set exactly when the encoding is constructed
(§8.1.2.5).

* A number from 0 to 30 has a single octet: the class in bits 8 and 7, the form in bit 6, and
  the number in bits 5 to 1 (§8.1.2.2)
* A larger number has a leading octet with bits 5 to 1 set to `11111` (§8.1.2.4.1), then the
  number in base 128, bit 8 set on every octet but the last, the first not `80` (§8.1.2.4.2)
-/
def identifierOctets (tag : Tag) (constructed : Bool) : ByteArray :=
  let leading := classBits tag.tagClass + if constructed then 0x20 else 0x00
  if tag.number ≤ 30 then [leading + UInt8.ofNat tag.number].toByteArray
  else ((leading + 0x1F) :: base128Octets tag.number).toByteArray

/-! ## Length octets (§8.1.3, §10.1) -/

/--
`length` contents octets have definite-form length octets: bits 7 to 1 of the initial octet count
at most 126 subsequent octets, since `0xFF` "shall not be used" (§8.1.3.5 b, c)
-/
def HasLengthOctets (length : Nat) : Prop :=
  length < 256 ^ 126

instance (length : Nat) : Decidable (HasLengthOctets length) :=
  inferInstanceAs (Decidable (_ < _))

/--
The length octets of `length` contents octets in the definite form with the fewest octets, as
DER requires (§10.1):

* up to 127, the short form: one octet holding `length` (§8.1.3.4)
* otherwise the long form: an initial octet `0x80` plus the number of subsequent octets, then
  `length` in base 256 with no leading zero octet (§8.1.3.5)

Without `HasLengthOctets length` there are no such octets. The initial octet then still counts
126, so it is never the reserved `0xFF`, and the result has more than the 127 octets of any length
octets: only its first 127 octets are length octets, of a smaller length.
-/
def lengthOctets (length : Nat) : ByteArray :=
  if length ≤ 127 then [UInt8.ofNat length].toByteArray
  else
    let digits := base256Digits length
    (UInt8.ofNat (0x80 + min digits.length 126) :: digits).toByteArray

/-! ## Encodings (§8.1.1) -/

/-- The tag, form and number of contents octets that the identifier and length octets carry -/
structure Header where
  tag : Tag
  constructed : Bool
  length : Nat
  deriving DecidableEq, Repr

/--
The identifier octets followed by the length octets (§8.1.1.1 a, b). Whether the form is the one
the tag's type requires, or the tag is reserved (X.680 Table 1), is not checked.
-/
def Header.octets (header : Header) : ByteArray :=
  identifierOctets header.tag header.constructed ++ lengthOctets header.length

/--
The encoding of a data value without its length octets: the tag of its type (§8.1.2.1), whether
it is constructed (§8.1.2.5), and its contents octets (§8.1.4)
-/
structure Encoding where
  tag : Tag
  constructed : Bool
  contents : ByteArray
  deriving DecidableEq

namespace Encoding

/-- Shows the contents octets as a list, since `ByteArray` has no `Repr` -/
instance : Repr Encoding where
  reprPrec encoding _ :=
    s!"\{ tag := {repr encoding.tag}, constructed := {encoding.constructed}, contents := \
      {encoding.contents.data.toList} }"

/-- The identifier and length octets of the encoding -/
def header (encoding : Encoding) : Header :=
  ⟨encoding.tag, encoding.constructed, encoding.contents.size⟩

/--
The complete encoding: identifier, length and contents octets (§8.1.1.1). There are no
end-of-contents octets, which follow only the indefinite form (§8.1.5) that DER excludes (§10.1).
It is a DER encoding only if `HasLengthOctets encoding.contents.size`.
-/
def octets (encoding : Encoding) : ByteArray :=
  encoding.header.octets ++ encoding.contents

/--
A constructed encoding whose contents octets are the complete encodings of `components`, in
order (for example §§8.9.2, 8.10.2)
-/
def ofComponents (tag : Tag) (components : List Encoding) : Encoding :=
  ⟨tag, true, concat (components.map octets)⟩

end Encoding

/-! ## Decoding -/

/--
The class, form and number in the identifier octets at `offset`, and the offset after them, or
`none` if the octets there are not identifier octets in the form §8.1.2 requires
-/
def decodeIdentifierAt? (bytes : ByteArray) (offset : Nat) : Option (Tag × Bool × Nat) := do
  let leading ← bytes[offset]?
  let tagClass : TagClass :=
    match leading >>> 6 with
    | 0 => .universal
    | 1 => .application
    | 2 => .contextSpecific
    | _ => .private
  let constructed := leading &&& 0x20 != 0
  let (number, next) ←
    if leading &&& 0x1F < 0x1F then some ((leading &&& 0x1F).toNat, offset + 1)
    else subsequent (bytes.size - offset) (offset + 1) 0
  if identifierOctets ⟨tagClass, number⟩ constructed == bytes.extract offset next then
    some (⟨tagClass, number⟩, constructed, next)
  else none
where
  /-- Reads base-128 subsequent octets from `offset` until one has bit 8 clear -/
  subsequent : Nat → Nat → Nat → Option (Nat × Nat)
    | 0, _, _ => none
    | fuel + 1, offset, number => do
      let octet ← bytes[offset]?
      let number := number * 128 + (octet &&& 0x7F).toNat
      if octet < 0x80 then some (number, offset + 1) else subsequent fuel (offset + 1) number

/--
The length in the length octets at `offset`, and the offset after them, or `none` if the octets
there are not definite-form length octets with the fewest octets (§§8.1.3, 10.1)
-/
def decodeLengthAt? (bytes : ByteArray) (offset : Nat) : Option (Nat × Nat) := do
  let initial ← bytes[offset]?
  let (length, next) ←
    if initial < 0x80 then some (initial.toNat, offset + 1)
    else
      let count := (initial &&& 0x7F).toNat
      if offset + 1 + count ≤ bytes.size then
        some ((bytes.extract (offset + 1) (offset + 1 + count)).data.foldl
          (fun value octet => value * 256 + octet.toNat) 0, offset + 1 + count)
      else none
  if lengthOctets length == bytes.extract offset next then some (length, next) else none

/--
The header at `offset` and the offset of the contents octets after it, or `none` if the octets
there are not DER identifier and length octets. The contents octets are not read.
-/
def Header.decodeAt? (bytes : ByteArray) (offset : Nat) : Option (Header × Nat) := do
  let (tag, constructed, afterIdentifier) ← decodeIdentifierAt? bytes offset
  let (length, afterLength) ← decodeLengthAt? bytes afterIdentifier
  some (⟨tag, constructed, length⟩, afterLength)

namespace Encoding

/--
The encoding at `offset` and the offset after its contents octets, or `none` if the octets there
do not start with DER identifier and length octets followed by that many contents octets
-/
def decodeAt? (bytes : ByteArray) (offset : Nat) : Option (Encoding × Nat) := do
  let (header, start) ← Header.decodeAt? bytes offset
  if start + header.length ≤ bytes.size then
    some (⟨header.tag, header.constructed, bytes.extract start (start + header.length)⟩,
      start + header.length)
  else none

/-- The encodings that `bytes` consists of, one after another, or `none` if it does not -/
def decodeAll? (bytes : ByteArray) : Option (List Encoding) :=
  go bytes.size 0
where
  /-- Reads encodings from `offset` to the end; each takes at least two octets -/
  go : Nat → Nat → Option (List Encoding)
    | 0, offset => if offset = bytes.size then some [] else none
    | fuel + 1, offset =>
      if offset = bytes.size then some []
      else do
        let (encoding, next) ← decodeAt? bytes offset
        let rest ← go fuel next
        some (encoding :: rest)

/-- The single encoding that `bytes` is, with no octets after it, or `none` -/
def decode? (bytes : ByteArray) : Option Encoding :=
  match decodeAt? bytes 0 with
  | some (encoding, next) => if next = bytes.size then some encoding else none
  | none => none

/-- The encodings of the components of a constructed encoding, or `none` -/
def components? (encoding : Encoding) : Option (List Encoding) :=
  if encoding.constructed then decodeAll? encoding.contents else none

end Encoding

end Standards.ITU.X690
