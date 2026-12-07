import Standards.ITU.X680.CharacterStrings
import Standards.ITU.X690.Encoding

/-!
# Restricted character string values

Their DER encodings (X.690 (02/2021) §8.23 with §10.2). Each type "shall be encoded as if it had
been declared: [UNIVERSAL x] IMPLICIT OCTET STRING" (§8.23.3), so the encoding takes the form
of an octetstring's (§8.14.4), which DER makes primitive (§10.2), and the contents octets are the
octets of §§8.23.4–8.23.10.

* NumericString, PrintableString (by §8.23.4), VisibleString and IA5String: the octets of
  ISO/IEC 2022 in an 8-bit environment with no explicit escape sequences (§8.23.5, Table 3), with
  register entry 6 as G0 and, for IA5String, register entry 1 as C0. Each character is then the
  one octet of its ISO/IEC 646 code position.
* UTF8String: the UTF-8 octets of ISO/IEC 10646 Annex D, each character in the fewest octets
  (§8.23.10), which are `String.toUTF8`.
* BMPString and UniversalString: the 2-octet and 4-octet canonical forms of ISO/IEC 10646, most
  significant octet first (§§8.23.7–8.23.8).

A value is a `String` whose characters satisfy the type's predicate in `X680`; for other strings
the result is not an encoding of the type. Not modelled, so neither the encoders nor the decoders
exclude them:

* the escape sequences of TeletexString and the other types defined by register entries
  (§8.23.5, §11.4), which `teletexString` leaves to the caller's contents octets;
* the ban on explicit escape sequences in NumericString, PrintableString, VisibleString and
  IA5String (§8.23.5.3, Table 3): IA5String includes ESC (`0x1B`), which `ia5String` and
  `ia5StringValue?` accept;
* the ban on announcers and escape sequences in UTF8String (§8.23.10), so ESC is accepted;
* the ban on signatures in UniversalString and BMPString (§§8.23.7–8.23.8), so for example
  `universalStringValue?` accepts `00 00 FE FF`;
* the control functions §8.23.9 excludes from BMPString and UniversalString values.

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/-- The octets of the ISO/IEC 646 code positions of the characters of `text`, one per character -/
def iso646Octets (text : String) : ByteArray :=
  (text.toList.map fun c => UInt8.ofNat c.toNat).toByteArray

/-- The 2-octet BMP form of each character of `text` (§8.23.8) -/
def bmpOctets (text : String) : ByteArray :=
  (text.toList.flatMap fun c => [UInt8.ofNat (c.toNat / 256), UInt8.ofNat c.toNat]).toByteArray

/-- The 4-octet canonical form of each character of `text` (§8.23.7) -/
def ucs4Octets (text : String) : ByteArray :=
  (text.toList.flatMap fun c =>
    [UInt8.ofNat (c.toNat / 2 ^ 24), UInt8.ofNat (c.toNat / 2 ^ 16), UInt8.ofNat (c.toNat / 2 ^ 8),
      UInt8.ofNat c.toNat]).toByteArray

/-- The DER encoding of a NumericString value (`X680.isNumericStringChar`), tag UNIVERSAL 18 -/
def numericString (text : String) : Encoding :=
  ⟨Tag.numericString, false, iso646Octets text⟩

/-- The DER encoding of a PrintableString value (`X680.isPrintableStringChar`), tag UNIVERSAL 19 -/
def printableString (text : String) : Encoding :=
  ⟨Tag.printableString, false, iso646Octets text⟩

/-- The DER encoding of a VisibleString value (`X680.isVisibleStringChar`), tag UNIVERSAL 26 -/
def visibleString (text : String) : Encoding :=
  ⟨Tag.visibleString, false, iso646Octets text⟩

/-- The DER encoding of an IA5String value (`X680.isIA5StringChar`), tag UNIVERSAL 22 -/
def ia5String (text : String) : Encoding :=
  ⟨Tag.ia5String, false, iso646Octets text⟩

/-- The DER encoding of a UTF8String value, tag UNIVERSAL 12 (§8.23.10) -/
def utf8String (text : String) : Encoding :=
  ⟨Tag.utf8String, false, text.toUTF8⟩

/-- The DER encoding of a BMPString value (`X680.isBMPStringChar`), tag UNIVERSAL 30 (§8.23.8) -/
def bmpString (text : String) : Encoding :=
  ⟨Tag.bmpString, false, bmpOctets text⟩

/-- The DER encoding of a UniversalString value, tag UNIVERSAL 28 (§8.23.7) -/
def universalString (text : String) : Encoding :=
  ⟨Tag.universalString, false, ucs4Octets text⟩

/--
The primitive encoding with tag UNIVERSAL 20 of TeletexString contents octets. Which octet
strings are the DER contents of a TeletexString value (§8.23.5, Table 3, §11.4) is not modelled.
-/
def teletexString (contents : ByteArray) : Encoding :=
  ⟨Tag.teletexString, false, contents⟩

/-! ## Decoding -/

/--
The string of characters, each allowed by `allowed`, whose ISO/IEC 646 octets are `contents`, or
`none`
-/
def iso646String? (allowed : Char → Bool) (contents : ByteArray) : Option String :=
  let chars := contents.data.toList.map fun octet => Char.ofNat octet.toNat
  if contents.data.toList.all (· < 0x80) && chars.all allowed then some (String.ofList chars)
  else none

/-- The NumericString value whose contents octets are `contents`, or `none` -/
def numericStringValue? (contents : ByteArray) : Option String :=
  iso646String? isNumericStringChar contents

/-- The PrintableString value whose contents octets are `contents`, or `none` -/
def printableStringValue? (contents : ByteArray) : Option String :=
  iso646String? isPrintableStringChar contents

/-- The VisibleString value whose contents octets are `contents`, or `none` -/
def visibleStringValue? (contents : ByteArray) : Option String :=
  iso646String? isVisibleStringChar contents

/-- The IA5String value whose contents octets are `contents`, or `none` -/
def ia5StringValue? (contents : ByteArray) : Option String :=
  iso646String? isIA5StringChar contents

/-- The UTF8String value whose contents octets are `contents`, or `none` if they are not UTF-8 -/
def utf8StringValue? (contents : ByteArray) : Option String :=
  String.fromUTF8? contents

/--
The characters whose code points are `points`, or `none` if one is not a Unicode scalar value
(`Char.ofNat` maps those to `'\0'`)
-/
def charsOfCodePoints? (points : List Nat) : Option (List Char) :=
  points.mapM fun point =>
    if (Char.ofNat point).toNat == point then some (Char.ofNat point) else none

/-- The BMPString value whose contents octets are `contents`, or `none` -/
def bmpStringValue? (contents : ByteArray) : Option String := do
  let octets := contents.data.toList
  if octets.length % 2 ≠ 0 then none
  let points := (List.range (octets.length / 2)).map fun i =>
    octets[2 * i]!.toNat * 256 + octets[2 * i + 1]!.toNat
  let chars ← charsOfCodePoints? points
  if chars.all isBMPStringChar then some (String.ofList chars) else none

/-- The UniversalString value whose contents octets are `contents`, or `none` -/
def universalStringValue? (contents : ByteArray) : Option String := do
  let octets := contents.data.toList
  if octets.length % 4 ≠ 0 then none
  let points := (List.range (octets.length / 4)).map fun i =>
    ((octets[4 * i]!.toNat * 256 + octets[4 * i + 1]!.toNat) * 256 + octets[4 * i + 2]!.toNat) *
      256 + octets[4 * i + 3]!.toNat
  let chars ← charsOfCodePoints? points
  some (String.ofList chars)

end Standards.ITU.X690
