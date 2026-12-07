/-!
# Values of the basic types

The Lean form of the abstract values of the ASN.1 types that the X.690 encoders take
(X.680 (02/2021)):

* BOOLEAN (clause 18) is `Bool`; INTEGER (19) and ENUMERATED (20, by its associated integer) are
  `Int`; NULL (24) is `Unit`; OCTET STRING (23) is `ByteArray`.
* BIT STRING (22) is `BitString`, a list of bits, leading bit first.
* OBJECT IDENTIFIER (32) is `ObjectIdentifier` and RELATIVE-OID (33) is `RelativeOid`, lists of
  arc numbers. `X660.IsObjectIdentifier` says which lists are object identifier values.
* SEQUENCE and SET values (25, 27) are structures of the module that defines the type, with an
  `Option` field for an OPTIONAL component (§25.11) and a plain field for a DEFAULT component,
  whose omission "shall be exactly equivalent to the insertion of the value" of the default
  (§25.12). SEQUENCE OF and SET OF values (26, 28) are lists.

Subtype constraints (clauses 49–51) are not part of these types.

Source: https://www.itu.int/rec/T-REC-X.680-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.680 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X680

/--
A bitstring value, leading bit first (§22.2): the element at index `n` is the bit numbered `n`
(§22.4), `true` for a one bit. Every list is a value, including the empty one (§22.14), and a
`NamedBitList` does not restrict the values (§22.6).
-/
abbrev BitString := List Bool

/--
The value without its trailing 0 bits (X.690 §3.14: "A 0 in the last position of a bitstring
value"). For a bitstring type with a `NamedBitList`, encoding rules may add or remove trailing
0 bits (§22.7), and DER removes them all (X.690 §11.2.2).
-/
def BitString.trimTrailingZeros (bits : BitString) : BitString :=
  (bits.reverse.dropWhile (· == false)).reverse

/--
The bits of `octets`, eight per octet, bit 8 of each octet first: the bitstring whose primitive
encoding has no unused bits and these subsequent octets (X.690 §8.6.2.1)
-/
def BitString.ofOctets (octets : ByteArray) : BitString :=
  octets.data.toList.flatMap fun octet => (List.range 8).reverse.map fun i => octet.toNat.testBit i

/--
An object identifier value: the numbers of its components, root arc first (§§32.9, 32.12;
X.660 §7.11). Every component is a non-negative integer (§32.4). The lists that are values are
those satisfying `X660.IsObjectIdentifier`.
-/
abbrev ObjectIdentifier := List Nat

/--
A relative object identifier value: the numbers of the arcs it identifies, below some node of the
OID tree (§33.6), first arc first. The empty list is not a value: `RelativeOIDComponentsList` and
`XMLRelativeOIDComponentList` have at least one component (§33.3).
-/
abbrev RelativeOid := List Nat

/-! ## Number form of object identifier values -/

/--
The value of the lexical item `number` (§12.8) whose text is `text`, or `none` if it is not a
`number`: "A "number" shall consist of one or more digits. The first digit shall not be zero
unless the "number" is a single digit." The digits are DIGIT ZERO to DIGIT NINE (§11.1, Table 2),
read as decimal notation (§12.8 NOTE).
-/
def number? (text : List UInt8) : Option Nat :=
  match text with
  | [] => none
  | first :: rest =>
    if text.all (fun c => 0x30 ≤ c && c ≤ 0x39) && (first != 0x30 || rest.isEmpty) then
      some (text.foldl (fun value digit => value * 10 + (digit.toNat - 0x30)) 0)
    else none

/--
The components of the `XMLObjectIdentifierValue` (§32.3) whose UTF-8 text is `text`, when every
component is in `XMLNumberForm`, or `none` otherwise. With only that form the productions are

```text
XMLObjIdComponentList ::= XMLObjIdComponent | XMLObjIdComponent & "." & XMLObjIdComponentList
XMLNumberForm ::= number
```

so the text is one or more `number`s separated by single FULL STOPs (`0x2E`) with no white-space
(the `&` of §12.1.4), and each `number` is the value of its component (§32.9). This is the
dotted-decimal form, for example `2.999.3`. A single component is grammatical here; the
two-component minimum is part of `X660.IsObjectIdentifier`.
-/
def xmlObjectIdentifierValue? (text : ByteArray) : Option ObjectIdentifier :=
  (text.data.toList.splitOn 0x2E).mapM number?

end Standards.ITU.X680
