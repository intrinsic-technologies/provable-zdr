import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadReturnSrc
import ProvableZdr.Gate.Proof.Crypto.LateCallOfInv

/-! # The LOAD arm's crypto return stores, closed

`LoadSetupsSrc` (the caller setups of the six LOAD wrappers at every source) is exactly the
shape of `Crypto.LateCalls.*At` (`Crypto/LateCallOfInv`, outside `HistoryInduction`):
`sec1DecodeAt`, `ecdhAt`, `publicKeyAt`, `labeledExtractAt`, `labeledExpandAt` and `gcmOpenAt`.
With them, `cryptoReturnStores_of_src`, `keyStores_of_src` and `load_scrub_of_src` need no input. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser

/-- The six LOAD wrapper setups at every source, from `Crypto.LateCalls`. -/
theorem loadSetupsSrc : LoadSetupsSrc :=
  ⟨Crypto.LateCalls.sec1DecodeAt, Crypto.LateCalls.ecdhAt, Crypto.LateCalls.publicKeyAt,
    Crypto.LateCalls.labeledExtractAt, Crypto.LateCalls.labeledExpandAt,
    Crypto.LateCalls.gcmOpenAt⟩

/-- `first_scrub_rest`'s LOAD input: the keys and the key-wrapping key at `gate_phase`'s RET. -/
theorem cryptoReturnStores : CryptoReturnStores :=
  cryptoReturnStores_of_src loadSetupsSrc

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
