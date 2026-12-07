import Standards.ITU.X680.Values
import Standards.ITU.X690.Encoding

/-!
# Boolean, integer, enumerated, bitstring, octetstring and null values

The DER encodings of these values (X.690 (02/2021) §§8.2–8.4, 8.6–8.8 with §§10.2, 11.1, 11.2),
each primitive, and the contents octets X.690 admits for them.

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/-! ## Boolean (§8.2, §11.1) -/

/--
The contents octets of a boolean value: a single octet (§8.2.1), zero for FALSE (§8.2.2) and
all eight bits set for TRUE, as DER requires (§11.1)
-/
def booleanContents (value : Bool) : ByteArray :=
  [if value then 0xFF else 0x00].toByteArray

/-- The DER encoding of a boolean value, primitive with tag UNIVERSAL 1 (§8.2.1) -/
def boolean (value : Bool) : Encoding :=
  ⟨Tag.boolean, false, booleanContents value⟩

/-- The value whose DER contents octets are `contents`, or `none` -/
def booleanValue? (contents : ByteArray) : Option Bool :=
  if contents == booleanContents true then some true
  else if contents == booleanContents false then some false
  else none

/-! ## Integer and enumerated (§§8.3–8.4) -/

/--
The contents octets of an integer value: the two's complement binary number equal to it, most
significant octet first (§8.3.3), in one or more octets (§8.3.1) and the fewest (§8.3.2 NOTE).
A nonnegative value is its base-256 digits after a zero octet when the first has bit 8 set; the
negative value `-(n + 1)` is the octets of `n` with every bit complemented. For example 0 is
`00`, 127 is `7F`, 128 is `00 80`, -128 is `80` and -129 is `FF 7F`.
-/
def integerContents (value : Int) : ByteArray :=
  (match value with
    | .ofNat n => nonnegative n
    | .negSucc n => (nonnegative n).map (~~~ ·)).toByteArray
where
  /-- The minimal two's complement octets of a nonnegative number -/
  nonnegative (n : Nat) : List UInt8 :=
    match base256Digits n with
    | [] => [0x00]
    | first :: rest => if first < 0x80 then first :: rest else 0x00 :: first :: rest

/-- The DER encoding of an integer value, primitive with tag UNIVERSAL 2 (§8.3.1) -/
def integer (value : Int) : Encoding :=
  ⟨Tag.integer, false, integerContents value⟩

/--
The encoding of an enumerated value is that of its associated integer (§8.4), primitive, with
the tag of the enumerated type, UNIVERSAL 10 (X.680 §20.7)
-/
def enumerated (value : Int) : Encoding :=
  ⟨Tag.enumerated, false, integerContents value⟩

/--
Octets are the contents of an integer encoding (§§8.3.1–8.3.2): one or more octets and, when
there are more than one, "the bits of the first octet and bit 8 of the second octet: a) shall
not all be ones; and b) shall not all be zero"
-/
def IsMinimalTwosComplement : List UInt8 → Prop
  | [] => False
  | [_] => True
  | first :: second :: _ => ¬ (first = 0xFF ∧ 0x80 ≤ second) ∧ ¬ (first = 0x00 ∧ second < 0x80)

instance : DecidablePred IsMinimalTwosComplement
  | [] => inferInstanceAs (Decidable False)
  | [_] => inferInstanceAs (Decidable True)
  | _ :: _ :: _ => inferInstanceAs (Decidable (¬ _ ∧ ¬ _))

/-- `contents` are the contents octets of an integer or enumerated encoding (§§8.3.1–8.3.2, 8.4) -/
def IsIntegerContents (contents : ByteArray) : Prop :=
  IsMinimalTwosComplement contents.data.toList

instance (contents : ByteArray) : Decidable (IsIntegerContents contents) :=
  inferInstanceAs (Decidable (IsMinimalTwosComplement _))

/--
The value of contents octets read as a two's complement binary number (§8.3.3 NOTE): their
unsigned big-endian value, less `2 ^ (8 * n)` for `n` octets when bit 8 of the first is one;
`0` for no octets
-/
def integerValue (contents : ByteArray) : Int :=
  let octets := contents.data.toList
  let unsigned : Nat := octets.foldl (fun value octet => value * 256 + octet.toNat) 0
  match octets with
  | first :: _ => if 0x80 ≤ first then unsigned - 2 ^ (8 * octets.length) else unsigned
  | [] => 0

/-- The integer whose contents octets are `contents`, or `none` if they are not such octets -/
def integerValue? (contents : ByteArray) : Option Int :=
  if IsIntegerContents contents then some (integerValue contents) else none

/-! ## Bitstring (§8.6, §§10.2, 11.2) -/

/-- The number of unused bits in the final octet that holds `length` bits, `0` to `7` (§8.6.2.2) -/
def unusedBitCount (length : Nat) : Nat :=
  (8 - length % 8) % 8

/-- The octet whose bits 8 down to 1 are `bits`, completed with zero bits -/
def octetOfBits (bits : List Bool) : UInt8 :=
  UInt8.ofNat (bits.foldl (fun value bit => 2 * value + bit.toNat) 0 * 2 ^ (8 - bits.length))

/--
The subsequent octets that hold `bits`, from bit 8 of the first octet on, the unused bits of the
final octet zero (§8.6.2.1, §11.2.1)
-/
def bitStringOctets : BitString → List UInt8
  | b8 :: b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: rest =>
    octetOfBits [b8, b7, b6, b5, b4, b3, b2, b1] :: bitStringOctets rest
  | [] => []
  | bits => [octetOfBits bits]

/--
The contents octets of the primitive encoding of a bitstring value (§8.6.2): an initial octet
counting the unused bits of the final subsequent octet (§8.6.2.2; zero for the empty bitstring,
§8.6.2.3), then the bits from the leading bit on (§8.6.2.1), with every unused bit zero
(§11.2.1). The bits are encoded as given; for a type with a `NamedBitList`, see
`namedBitString`.
-/
def bitStringContents (bits : BitString) : ByteArray :=
  (UInt8.ofNat (unusedBitCount bits.length) :: bitStringOctets bits).toByteArray

/--
The DER encoding of a bitstring value: primitive (§10.2, removing the sender's option of §8.6.1)
with tag UNIVERSAL 3. For example `'0A3B5F291CD'H` is `03 07 04 0A 3B 5F 29 1C D0` (§8.6.4.2).
-/
def bitString (bits : BitString) : Encoding :=
  ⟨Tag.bitString, false, bitStringContents bits⟩

/--
The DER encoding of a value of a bitstring type with a `NamedBitList`, where X.680 §22.7 applies:
"the bitstring shall have all trailing 0 bits removed before it is encoded" (§11.2.2). A value
with no 1 bits is `03 01 00` (§11.2.2 NOTE 2).
-/
def namedBitString (bits : BitString) : Encoding :=
  bitString bits.trimTrailingZeros

/--
`contents` are the contents octets of a DER bitstring encoding: an initial octet from 0 to 7
(§8.6.2.2), zero when there are no subsequent octets (§8.6.2.3), and the unused bits, bits 1 to
`initial` of the final octet, all zero (§11.2.1)
-/
def IsBitStringContents (contents : ByteArray) : Prop :=
  match contents.data.toList with
  | [] => False
  | initial :: rest =>
    initial ≤ 7 ∧ (rest = [] → initial = 0) ∧
      ∀ last ∈ rest.getLast?, last.toNat % 2 ^ initial.toNat = 0

instance (contents : ByteArray) : Decidable (IsBitStringContents contents) := by
  unfold IsBitStringContents; split <;> infer_instance

/--
The bitstring value whose DER contents octets are `contents`, or `none`, for a bitstring type
without a `NamedBitList`, whose values keep their trailing 0 bits. For a type with one, use
`namedBitStringValue?`.
-/
def bitStringValue? (contents : ByteArray) : Option BitString :=
  match contents.data.toList with
  | [] => none
  | initial :: rest =>
    let bits := (BitString.ofOctets rest.toByteArray).take (8 * rest.length - initial.toNat)
    if bitStringContents bits == contents then some bits else none

/--
`contents` are the contents octets of the DER encoding of a value of a bitstring type with a
`NamedBitList` (`namedBitString`): DER bitstring contents (`IsBitStringContents`) whose last bit
is a 1 bit, since "the bitstring shall have all trailing 0 bits removed before it is encoded"
(§11.2.2), or the single initial octet `00` of a value with no 1 bits (§11.2.2 NOTE 2). The last
bit is bit `initial + 1` of the final octet. For example `02 84` (bits `100001`) are such
contents, while `00 80` (bits `10000000`) are not; that value is `07 80`.
-/
def IsNamedBitStringContents (contents : ByteArray) : Prop :=
  IsBitStringContents contents ∧
    match contents.data.toList with
    | [] => False
    | initial :: rest => ∀ last ∈ rest.getLast?, last.toNat.testBit initial.toNat = true

instance (contents : ByteArray) : Decidable (IsNamedBitStringContents contents) := by
  unfold IsNamedBitStringContents; split <;> infer_instance

/--
The value whose DER encoding as a value of a bitstring type with a `NamedBitList` has the
contents octets `contents`, or `none`: the `bitStringValue?` of `contents` when it has no
trailing 0 bits (§11.2.2). It accepts exactly the contents octets of `namedBitString`.
-/
def namedBitStringValue? (contents : ByteArray) : Option BitString :=
  match bitStringValue? contents with
  | some bits => if bits.trimTrailingZeros == bits then some bits else none
  | none => none

/-! ## Octetstring (§8.7, §10.2) and null (§8.8) -/

/--
The DER encoding of an octetstring value: primitive (§10.2, removing the sender's option of
§8.7.1) with tag UNIVERSAL 4, the contents octets the octets of the value in order (§8.7.2)
-/
def octetString (octets : ByteArray) : Encoding :=
  ⟨Tag.octetString, false, octets⟩

/-- The encoding of the null value: primitive (§8.8.1) with no contents octets (§8.8.2), `05 00` -/
def null : Encoding :=
  ⟨Tag.null, false, .empty⟩

end Standards.ITU.X690
