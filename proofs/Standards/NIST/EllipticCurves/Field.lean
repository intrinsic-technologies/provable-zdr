import Standards.SECG.ECC.Curve

/-!
# Prime-field auxiliary operations

Prime-field operations used with the curves of SP 800-186: arithmetic in GF(p) (§3.1.2,
Appendices E.4 and F.2), which reduces its inputs modulo `p`, and the square roots of Appendix E.3,
Tonelli-Shanks and its `p ≡ 3 mod 4` case. Subtraction and inversion are those of the SEC 1 model,
`Curve.fieldSub` and `Curve.inverse`. Inversion and the square roots state the primes they are
valid for.

Source: https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf. Vendored; see gateway/crypto/.
Licence: NIST SP 800-186 is a U.S. government work in the public domain in the United States (17 U.S.C. 105); the vendored copy carries no separate licence file.
-/

set_option autoImplicit false

namespace Standards.NIST.EllipticCurves.Field

/--
Return `value^((p+1)/4) mod p`, whichever of the two roots it is, when it squares to `value` modulo
a prime `p ≡ 3 mod 4`, else `none` (SP 800-186, Appendix E.3). Not a general prime-field root.
-/
def sqrtMod3Mod4 (p value : Nat) : Option Nat :=
  let root := Standards.SECG.ECC.Curve.powMod p value ((p + 1) / 4)
  if root * root % p == value % p then some root else none

end Standards.NIST.EllipticCurves.Field
