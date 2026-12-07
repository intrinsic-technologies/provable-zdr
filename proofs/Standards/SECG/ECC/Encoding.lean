/-!
# Integer encodings

Big-endian octet-string conversions of integers and field elements (SEC 1 v2.0, §§2.3.5–2.3.8).
-/

set_option autoImplicit false

namespace Standards.SECG.ECC.Encoding

/-- Unsigned big-endian integer represented by an octet string (SEC 1 v2.0, §2.3.8) -/
def octetsToNat (input : ByteArray) : Nat :=
  input.data.foldl (fun value byte => 256 * value + byte.toNat) 0

/--
Encode `value` in `length` big-endian octets, truncating high bits. SEC 1 v2.0, §2.3.7 requires
`value < 256^length`.
-/
def natToOctets (length value : Nat) : ByteArray :=
  ⟨(Array.range length).map fun i => UInt8.ofNat (value / 256 ^ (length - 1 - i) % 256)⟩

/--
Octet-string length `⌈(log₂ p)/8⌉` of an element of the field of prime order `p`
(SEC 1 v2.0, §2.3.5)
-/
def fieldElementBytes (p : Nat) : Nat := (p.log2 + 8) / 8

/--
Encode an element of the field of prime order `p`, an integer in `[0, p − 1]`, in big-endian
octets of the field's length (SEC 1 v2.0, §2.3.5)
-/
def fieldElementToOctets (p x : Nat) : ByteArray := natToOctets (fieldElementBytes p) x

/--
Decode an octet string of the field's length to an element of the field of prime order `p`;
`none` for another length or an integer outside `[0, p − 1]` (SEC 1 v2.0, §2.3.6)
-/
def octetsToFieldElement (p : Nat) (input : ByteArray) : Option Nat :=
  let x := octetsToNat input
  if input.size = fieldElementBytes p ∧ x < p then some x else none

end Standards.SECG.ECC.Encoding
