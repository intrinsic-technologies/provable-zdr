/-!
# Tags

ASN.1 tags (X.680 (02/2021) clause 8): a class and a number, the universal class assignments of
Table 1, the tags written by a type prefix (§31.2.4), and the canonical order for tags (§8.6)
that the distinguished encoding of a set value uses (X.690 §10.3). Whether an encoding is
primitive or constructed is not part of a tag; it belongs to the encoding (X.690 §8.1.2.5).

Source: https://www.itu.int/rec/T-REC-X.680-202102-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.680 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X680

/-- The four tag classes (§8.1) -/
inductive TagClass where
  | universal
  | application
  | contextSpecific
  | «private»
  deriving DecidableEq, Repr

/-- A tag: a class and a number within the class, "a non-negative integer" (§§8.1–8.2) -/
structure Tag where
  tagClass : TagClass
  number : Nat
  deriving DecidableEq, Repr

namespace Tag

/-- `[UNIVERSAL number]` -/
def universal (number : Nat) : Tag := ⟨.universal, number⟩

/-- `[APPLICATION number]` -/
def application (number : Nat) : Tag := ⟨.application, number⟩

/-- `[number]`: a type prefix with an empty class has a context-specific tag (§31.2.4) -/
def contextSpecific (number : Nat) : Tag := ⟨.contextSpecific, number⟩

/-- `[PRIVATE number]` -/
def «private» (number : Nat) : Tag := ⟨.private, number⟩

/-! ## Universal class tag assignments (§8.4, Table 1)

UNIVERSAL 0 is reserved for use by the encoding rules, 15 for future editions, and 37 onwards
for addenda; they have no names here.
-/

/-- UNIVERSAL 1, the boolean type (§18.2) -/
def boolean : Tag := universal 1
/-- UNIVERSAL 2, the integer type (§19.8) -/
def integer : Tag := universal 2
/-- UNIVERSAL 3, the bitstring type (§22.8) -/
def bitString : Tag := universal 3
/-- UNIVERSAL 4, the octetstring type (§23.2) -/
def octetString : Tag := universal 4
/-- UNIVERSAL 5, the null type (§24.2) -/
def null : Tag := universal 5
/-- UNIVERSAL 6, the object identifier type (§32.2) -/
def objectIdentifier : Tag := universal 6
/-- UNIVERSAL 7, the object descriptor type (§48.3) -/
def objectDescriptor : Tag := universal 7
/-- UNIVERSAL 8, the external type and instance-of type -/
def external : Tag := universal 8
/-- UNIVERSAL 9, the real type -/
def real : Tag := universal 9
/-- UNIVERSAL 10, the enumerated type (§20.7) -/
def enumerated : Tag := universal 10
/-- UNIVERSAL 11, the embedded-pdv type -/
def embeddedPdv : Tag := universal 11
/-- UNIVERSAL 12, UTF8String (Table 8) -/
def utf8String : Tag := universal 12
/-- UNIVERSAL 13, the relative object identifier type (§33.2) -/
def relativeOid : Tag := universal 13
/-- UNIVERSAL 14, the time type -/
def time : Tag := universal 14
/-- UNIVERSAL 16, the sequence and sequence-of types (§§25.17, 26.2) -/
def sequence : Tag := universal 16
/-- UNIVERSAL 17, the set and set-of types (§§27.5, 28.2) -/
def set : Tag := universal 17
/-- UNIVERSAL 18, NumericString (Table 8) -/
def numericString : Tag := universal 18
/-- UNIVERSAL 19, PrintableString (Table 8) -/
def printableString : Tag := universal 19
/-- UNIVERSAL 20, TeletexString (T61String) (Table 8) -/
def teletexString : Tag := universal 20
/-- UNIVERSAL 21, VideotexString (Table 8) -/
def videotexString : Tag := universal 21
/-- UNIVERSAL 22, IA5String (Table 8) -/
def ia5String : Tag := universal 22
/-- UNIVERSAL 23, UTCTime (§47.3) -/
def utcTime : Tag := universal 23
/-- UNIVERSAL 24, GeneralizedTime (§46.3) -/
def generalizedTime : Tag := universal 24
/-- UNIVERSAL 25, GraphicString (Table 8) -/
def graphicString : Tag := universal 25
/-- UNIVERSAL 26, VisibleString (ISO646String) (Table 8) -/
def visibleString : Tag := universal 26
/-- UNIVERSAL 27, GeneralString (Table 8) -/
def generalString : Tag := universal 27
/-- UNIVERSAL 28, UniversalString (Table 8) -/
def universalString : Tag := universal 28
/-- UNIVERSAL 29, the unrestricted character string type -/
def characterString : Tag := universal 29
/-- UNIVERSAL 30, BMPString (Table 8) -/
def bmpString : Tag := universal 30
/-- UNIVERSAL 31, DATE -/
def date : Tag := universal 31
/-- UNIVERSAL 32, TIME-OF-DAY -/
def timeOfDay : Tag := universal 32
/-- UNIVERSAL 33, DATE-TIME -/
def dateTime : Tag := universal 33
/-- UNIVERSAL 34, DURATION -/
def duration : Tag := universal 34
/-- UNIVERSAL 35, the OID internationalized resource identifier type -/
def oidIri : Tag := universal 35
/-- UNIVERSAL 36, the relative OID internationalized resource identifier type -/
def relativeOidIri : Tag := universal 36

/-! ## Canonical order (§8.6) -/

/-- Position of a class in the canonical order: universal, application, context-specific, private
(§8.6 a) -/
def classRank : TagClass → Nat
  | .universal => 0
  | .application => 1
  | .contextSpecific => 2
  | .private => 3

/--
`tag` precedes `other` in the canonical order for tags (§8.6): its class comes first (a), or the
classes are equal and its number is smaller (b)
-/
def CanonicalLT (tag other : Tag) : Prop :=
  classRank tag.tagClass < classRank other.tagClass ∨
    (tag.tagClass = other.tagClass ∧ tag.number < other.number)

instance (tag other : Tag) : Decidable (CanonicalLT tag other) :=
  inferInstanceAs (Decidable (_ ∨ _))

end Tag

end Standards.ITU.X680
