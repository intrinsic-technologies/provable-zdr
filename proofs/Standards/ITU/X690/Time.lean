import Standards.ITU.X680.Time
import Standards.ITU.X690.Encoding

/-!
# UTCTime and GeneralizedTime values

Their DER encodings (X.690 (02/2021) §8.25 with §§10.2, 11.7, 11.8). The useful types "shall be
encoded as if they had been replaced by their definitions" (§8.25), `[UNIVERSAL 23] IMPLICIT
VisibleString` and `[UNIVERSAL 24] IMPLICIT VisibleString` (X.680 §§47.3, 46.3): primitive, as
DER requires of restricted character strings (§10.2), with the VisibleString characters as
contents octets (§8.23.5). The characters used are the digits `0`–`9` (`0x30`–`0x39`), FULL STOP
(`0x2E`) and `Z` (`0x5A`).

Source: https://www.itu.int/rec/T-REC-X.690-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.690 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X690

open X680

/-- The last `width` decimal digits of `value`, most significant first, as characters -/
def decimalOctets (width value : Nat) : List UInt8 :=
  (List.range width).reverse.map fun i => UInt8.ofNat (0x30 + value / 10 ^ i % 10)

/--
The contents octets of a UTCTime value, `YYMMDDhhmmssZ`: DER requires the final `Z` and the
seconds (§§11.8.1–11.8.2). For a `UTCTime.Valid` value midnight is `000000` (§11.8.3).
-/
def utcTimeContents (time : UTCTime) : ByteArray :=
  (decimalOctets 2 time.twoDigitYear ++ decimalOctets 2 time.month ++ decimalOctets 2 time.day ++
    decimalOctets 2 time.hour ++ decimalOctets 2 time.minute ++ decimalOctets 2 time.second ++
    [0x5A]).toByteArray

/-- The DER encoding of a UTCTime value, primitive with tag UNIVERSAL 23 -/
def utcTime (time : UTCTime) : Encoding :=
  ⟨Tag.utcTime, false, utcTimeContents time⟩

/--
The contents octets of a GeneralizedTime value, `YYYYMMDDhhmmss[.f…]Z`: DER requires the final
`Z` and the seconds (§§11.7.1–11.7.2); "The fractional-seconds elements, if present, shall omit
all trailing zeros; if the elements correspond to 0, they shall be wholly omitted, and the
decimal point element also shall be omitted" (§11.7.3); the decimal point is "." (§11.7.4). For a
`GeneralizedTime.Valid` value midnight is `000000` (§11.7.5).
-/
def generalizedTimeContents (time : GeneralizedTime) : ByteArray :=
  let fraction := (time.fraction.reverse.dropWhile (· == 0)).reverse
  (decimalOctets 4 time.year ++ decimalOctets 2 time.month ++ decimalOctets 2 time.day ++
    decimalOctets 2 time.hour ++ decimalOctets 2 time.minute ++ decimalOctets 2 time.second ++
    (if fraction = [] then [] else 0x2E :: fraction.map fun digit => UInt8.ofNat (0x30 + digit)) ++
    [0x5A]).toByteArray

/-- The DER encoding of a GeneralizedTime value, primitive with tag UNIVERSAL 24 -/
def generalizedTime (time : GeneralizedTime) : Encoding :=
  ⟨Tag.generalizedTime, false, generalizedTimeContents time⟩

/-- `contents` are the contents octets of the DER encoding of a UTCTime value -/
def IsUTCTimeContents (contents : ByteArray) : Prop :=
  ∃ time : UTCTime, time.Valid ∧ contents = utcTimeContents time

/--
`contents` are the contents octets of the DER encoding of a GeneralizedTime value. For example
`19920722132100.3Z` is, and `19920520240000Z` (midnight) and `19920622123421.0Z` (trailing zero)
are not (§11.7.5).
-/
def IsGeneralizedTimeContents (contents : ByteArray) : Prop :=
  ∃ time : GeneralizedTime, time.Valid ∧ contents = generalizedTimeContents time

/-! ## Decoding -/

/-- The digit values of `octets`, or `none` unless they are all decimal digit characters -/
def digitValues? (octets : List UInt8) : Option (List Nat) :=
  octets.mapM fun octet => if 0x30 ≤ octet && octet ≤ 0x39 then some (octet.toNat - 0x30) else none

/-- The number that the decimal digit characters `octets` write, or `none` -/
def decimalValue? (octets : List UInt8) : Option Nat :=
  (digitValues? octets).map (·.foldl (fun value digit => 10 * value + digit) 0)

/-- The UTCTime value whose DER contents octets are `contents`, or `none` -/
def utcTimeValue? (contents : ByteArray) : Option UTCTime := do
  let octets := contents.data.toList
  let field (start : Nat) := decimalValue? ((octets.drop start).take 2)
  let time : UTCTime :=
    ⟨← field 0, ← field 2, ← field 4, ← field 6, ← field 8, ← field 10⟩
  if time.Valid ∧ utcTimeContents time = contents then some time else none

/--
The GeneralizedTime value whose DER contents octets are `contents`, or `none`. Its fraction has
no trailing zero.
-/
def generalizedTimeValue? (contents : ByteArray) : Option GeneralizedTime := do
  let octets := contents.data.toList
  let field (start width : Nat) := decimalValue? ((octets.drop start).take width)
  let fraction ← match (octets.drop 14).dropLast with
    | [] => some []
    | 0x2E :: digits => digitValues? digits
    | _ => none
  let time : GeneralizedTime :=
    ⟨← field 0 4, ← field 4 2, ← field 6 2, ← field 8 2, ← field 10 2, ← field 12 2, fraction⟩
  if time.Valid ∧ generalizedTimeContents time = contents then some time else none

end Standards.ITU.X690
