/-!
# Object identifier values

The constraints of ITU-T X.660 (07/2011) on the primary integer values of the arcs of the
international OID tree, which X.680 (02/2021) §32.11 makes the semantics of OBJECT IDENTIFIER
values and X.690 (02/2021) §8.19.4 relies on to pack the first two components.

Source: https://www.itu.int/rec/T-REC-X.660-201107-I/en. Vendored; see gateway/crypto/.
Licence: ITU-T Recommendation X.660 is copyright ITU (all rights reserved); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.ITU.X660

/--
`components` is an object identifier value: the primary integer values of the arcs from the
root of the OID tree, root arc first (X.660 §7.11).

1. There are at least two components: X.680 §32.11 NOTE, "Rec. ITU-T X.660 | ISO/IEC 9834-1
   requires that an object identifier value shall contain at least two arcs"
2. The root arc is 0, 1 or 2 (X.660 §7.6 a)
3. Beneath root arcs 0 and 1 the second arc is 0 to 39 (X.660 §7.6 b)

Every other arc, including every arc beneath root arc 2, is unbounded (X.660 §7.6). Under these
rules the first subidentifier `X * 40 + Y` of X.690 §8.19.4 determines `X` and `Y`.
-/
def IsObjectIdentifier (components : List Nat) : Prop :=
  match components with
  | root :: second :: _ => root ≤ 2 ∧ (root ≤ 1 → second ≤ 39)
  | _ => False

instance : DecidablePred IsObjectIdentifier
  | _ :: _ :: _ => inferInstanceAs (Decidable (_ ∧ _))
  | [] => inferInstanceAs (Decidable False)
  | [_] => inferInstanceAs (Decidable False)

end Standards.ITU.X660
