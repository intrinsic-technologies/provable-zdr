import Hkdf.Proofs.ExpandFromPrk.Wrapper
import Hkdf.Proofs.Key
import Hkdf.Proofs.Common.SHA256.Correctness
import Hkdf.Proofs.NewExpand.Expand

namespace Hkdf.Statements
open Hkdf.Spec.Program Hkdf.Proofs.Common Hkdf.Proofs.ExpandFromPrk

theorem hkdf_sha256_expand_writes_okm_or_rejects_lengths : Hkdf.Contracts.ExpandFromPrk := by
  intro bindings initial prk info length env supported call
  by_cases short : prk.size < 32
  · rw [expandFromPrk_sha256_invalidPrkLength _ _ _ short]
    exact rejects_short_prk env supported call short
  · exact accepts_of_callees env supported call (Nat.le_of_not_gt short)
      Hkdf.Proofs.Key.normalize_correct SHA256.compression_correct Hkdf.Proofs.NewExpand.expandArray
end Hkdf.Statements
