/-!
# Restricted character string types

The characters of the restricted character string types that the X.690 encoders cover
(X.680 (02/2021) clause 41, Table 8). A value is a `String` whose characters all satisfy the
type's predicate. Characters are Unicode scalar values (Lean `Char`), which identify the
characters of ISO/IEC 10646 (§41.6), and for the types defined by register entries 1 and 6 they
are the characters with the same code positions as ISO/IEC 646 (`0x00`–`0x7F`).

TeletexString, VideotexString, GraphicString and GeneralString are defined by register entries
of the ISO International Register of Coded Character Sets beyond 1 and 6 (Table 8) and have no
predicate here.

Source: https://www.itu.int/rec/T-REC-X.680-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.680 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X680

/-- A character of NumericString (§41.2, Table 9): the digits `0` to `9` and SPACE -/
def isNumericStringChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || c == ' '

/--
A character of PrintableString (§41.4, Table 10): the Latin capital and small letters, the digits,
SPACE, and `' ( ) + , - . / : = ?`
-/
def isPrintableStringChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
    " '()+,-./:=?".contains c

/--
A character of VisibleString (ISO646String): register entry 6 plus SPACE (Table 8), the graphic
characters of ISO/IEC 646 at `0x20` to `0x7E`
-/
def isVisibleStringChar (c : Char) : Bool :=
  0x20 ≤ c.toNat && c.toNat ≤ 0x7E

/--
A character of IA5String: register entries 1 (the C0 control characters) and 6, plus SPACE and
DELETE (Table 8), the characters of ISO/IEC 646 at `0x00` to `0x7F`
-/
def isIA5StringChar (c : Char) : Bool :=
  c.toNat ≤ 0x7F

/--
A character of BMPString: a character of the Basic Multilingual Plane, "those corresponding to
the first 64K-2 cells, less cells whose encoding is used to address characters outside the Basic
Multilingual Plane" (§41.15). A `Char` is never a surrogate cell, so this is `c < U+FFFE`.
UniversalString (§41.6) and UTF8String (§41.16) admit every character.
-/
def isBMPStringChar (c : Char) : Bool :=
  c.toNat < 0xFFFE

end Standards.ITU.X680
