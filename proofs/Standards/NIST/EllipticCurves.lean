import Standards.NIST.EllipticCurves.P256
import Standards.NIST.EllipticCurves.Field

/-!
# NIST elliptic-curve domain parameters and auxiliary operations

Models from SP 800-186. Named parameter sets live in individual curve modules; auxiliary
field operations are shared.

Source: https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf. Vendored; see gateway/crypto/.
Licence: NIST SP 800-186 is a U.S. government work in the public domain in the United States (17 U.S.C. 105); the vendored copy carries no separate licence file.
-/
