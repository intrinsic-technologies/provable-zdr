import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongPadding
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandComplete
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractUpdate
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows

/-- Long extract from SHA entry to the normalized digest's copy-out block. -/
theorem longSalt : LongSaltDigestPrefix := longSaltOfPadding longSaltPadding

/-- The HMAC finalizer at 0x2000dd90 on the paired run, from its entry to its return. -/
theorem finalizerRows : Extract.FinalizerRows := Extract.Finalizer.rows

/-- Extract after the initial 64-byte pad, through the wrapper's first RET. -/
theorem extractHmac : HmacReturnRows .extract 0x200014be :=
  Extract.hmacOfRows longSalt Extract.updateRows (Extract.finalizeOf finalizerRows)

/-- Expand after the initial 64-byte pad, through the wrapper's first RET. -/
theorem expandHmac : HmacReturnRows .expand 0x2000129a :=
  Expand.hmacOfBodyRows Expand.bodyRows

theorem remainingRows : HkdfRemainingRows := ⟨longSalt, extractHmac, expandHmac⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
