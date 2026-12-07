import Standards.ITU.X660.ObjectIdentifier
import Standards.ITU.X680.Values
import Standards.ITU.X690.Encoding

/-!
# Object identifier and relative object identifier values

Their encodings (X.690 (02/2021) §§8.19–8.20), which BER, CER and DER share: §8.19.2 already
requires each subidentifier in the fewest octets, and clauses 10 and 11 add nothing for them.

§8.19.2: "The contents octets shall be an (ordered) list of encodings of subidentifiers (see
8.19.3 and 8.19.4) concatenated together. Each subidentifier is represented as a series of (one
or more) octets. Bit 8 of each octet indicates whether it is the last in the series: bit 8 of
the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the
series collectively encode the subidentifier. […] The subidentifier shall be encoded in the
fewest possible octets, that is, the leading octet of the subidentifier shall not have the value
80₁₆."

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/--
The subidentifiers of an object identifier value with components `X, Y, …`: one fewer than the
components (§8.19.3), the first `X * 40 + Y` (§8.19.4), and each later one the next component
(§8.19.5). A list of fewer than two components has none; it is not a value
(`X660.IsObjectIdentifier`).
-/
def subidentifiers : ObjectIdentifier → List Nat
  | first :: second :: rest => (first * 40 + second) :: rest
  | _ => []

/--
The contents octets of an object identifier value: its subidentifiers, each in base 128 in the
fewest octets (`base128Octets`), concatenated (§8.19.2). They are the contents of the value
`components` when `X660.IsObjectIdentifier components`; for other lists the formula of §8.19.4
can coincide with a value's, for example `[0, 40]` and `[1, 0]`.
-/
def objectIdentifierContents (components : ObjectIdentifier) : ByteArray :=
  ((subidentifiers components).flatMap base128Octets).toByteArray

/--
The encoding of an object identifier value, primitive (§8.19.1) with tag UNIVERSAL 6. For
example `{2 999 3}` is `06 03 88 37 03` (§8.19.5 EXAMPLE).
-/
def objectIdentifier (components : ObjectIdentifier) : Encoding :=
  ⟨Tag.objectIdentifier, false, objectIdentifierContents components⟩

/--
The contents octets of a relative object identifier value: one sub-identifier per arc (§§8.20.3,
8.20.4), each encoded as in §8.19.2 (§8.20.2)
-/
def relativeOidContents (arcs : RelativeOid) : ByteArray :=
  (arcs.flatMap base128Octets).toByteArray

/--
The encoding of a relative object identifier value, primitive (§8.20.1) with tag UNIVERSAL 13.
For example `{8571 3 2}` is `0D 04 C2 7B 03 02` (§8.20.5).
-/
def relativeOid (arcs : RelativeOid) : Encoding :=
  ⟨Tag.relativeOid, false, relativeOidContents arcs⟩

/--
`octets` are a concatenation of subidentifier encodings (§8.19.2), where `atStart` says whether
the first octet starts one: no encoding starts with `80`, and the last octet ends one
-/
def SubidentifierOctets : (atStart : Bool) → (octets : List UInt8) → Prop
  | atStart, [] => atStart = true
  | atStart, octet :: rest =>
    (atStart = true → octet ≠ 0x80) ∧ SubidentifierOctets (decide (octet < 0x80)) rest

instance SubidentifierOctets.instDecidable :
    (atStart : Bool) → (octets : List UInt8) → Decidable (SubidentifierOctets atStart octets)
  | atStart, [] => inferInstanceAs (Decidable (atStart = true))
  | _, octet :: rest =>
    have := SubidentifierOctets.instDecidable (decide (octet < 0x80)) rest
    inferInstanceAs (Decidable ((_ → _) ∧ _))

/--
`contents` are the contents octets of an object identifier value: one or more subidentifier
encodings (§§8.19.2–8.19.3, an object identifier value having at least two components). Every
natural number is `X * 40 + Y` for exactly one pair of first components that
`X660.IsObjectIdentifier` allows (0 to 39 for `X = 0`, 40 to 79 for `X = 1`, 80 on for `X = 2`)
and later subidentifiers are unbounded (§8.19.5), so the values add no condition.
-/
def IsObjectIdentifierContents (contents : ByteArray) : Prop :=
  contents.size ≠ 0 ∧ SubidentifierOctets true contents.data.toList

instance (contents : ByteArray) : Decidable (IsObjectIdentifierContents contents) :=
  inferInstanceAs (Decidable (_ ∧ _))

/--
`contents` are the contents octets of a relative object identifier value: one or more
sub-identifier encodings (§§8.20.2–8.20.3; a value has at least one arc, X.680 §33.3)
-/
def IsRelativeOidContents (contents : ByteArray) : Prop :=
  contents.size ≠ 0 ∧ SubidentifierOctets true contents.data.toList

instance (contents : ByteArray) : Decidable (IsRelativeOidContents contents) :=
  inferInstanceAs (Decidable (_ ∧ _))

/--
The subidentifiers that `octets` encode (§8.19.2), or `none` if they are not a concatenation of
subidentifier encodings
-/
def subidentifiers? (octets : List UInt8) : Option (List Nat) :=
  go 0 true octets
where
  /-- Reads from a series whose octets so far have the value `value` -/
  go (value : Nat) (atStart : Bool) : List UInt8 → Option (List Nat)
    | [] => if atStart then some [] else none
    | octet :: rest =>
      if atStart && octet == 0x80 then none
      else if octet < 0x80 then (go 0 true rest).map ((value * 128 + octet.toNat) :: ·)
      else go (value * 128 + (octet.toNat - 0x80)) false rest

/--
The object identifier value whose contents octets are `contents`, or `none`. The first
subidentifier `s` gives the first two components as `(0, s)` below 40, `(1, s - 40)` below 80
and `(2, s - 80)` otherwise, the only split that `X660.IsObjectIdentifier` allows (§8.19.4
NOTE); the others are the later components (§8.19.5).
-/
def objectIdentifierValue? (contents : ByteArray) : Option ObjectIdentifier :=
  match subidentifiers? contents.data.toList with
  | some (first :: rest) =>
    if first < 40 then some (0 :: first :: rest)
    else if first < 80 then some (1 :: (first - 40) :: rest)
    else some (2 :: (first - 80) :: rest)
  | _ => none

/-- The relative object identifier value whose contents octets are `contents`, or `none` -/
def relativeOidValue? (contents : ByteArray) : Option RelativeOid :=
  match subidentifiers? contents.data.toList with
  | some (first :: rest) => some (first :: rest)
  | _ => none

end Standards.ITU.X690
