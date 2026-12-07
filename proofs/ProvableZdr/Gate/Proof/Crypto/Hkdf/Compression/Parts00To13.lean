import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem links00 : ∀ ins ∈ Decoded.part00, RowLink ins := by check_compression_part
theorem links01 : ∀ ins ∈ Decoded.part01, RowLink ins := by check_compression_part
theorem links02 : ∀ ins ∈ Decoded.part02, RowLink ins := by check_compression_part
theorem links03 : ∀ ins ∈ Decoded.part03, RowLink ins := by check_compression_part
theorem links04 : ∀ ins ∈ Decoded.part04, RowLink ins := by check_compression_part
theorem links05 : ∀ ins ∈ Decoded.part05, RowLink ins := by check_compression_part
theorem links06 : ∀ ins ∈ Decoded.part06, RowLink ins := by check_compression_part
theorem links07 : ∀ ins ∈ Decoded.part07, RowLink ins := by check_compression_part
theorem links08 : ∀ ins ∈ Decoded.part08, RowLink ins := by check_compression_part
theorem links09 : ∀ ins ∈ Decoded.part09, RowLink ins := by check_compression_part
theorem links10 : ∀ ins ∈ Decoded.part10, RowLink ins := by check_compression_part
theorem links11 : ∀ ins ∈ Decoded.part11, RowLink ins := by check_compression_part
theorem links12 : ∀ ins ∈ Decoded.part12, RowLink ins := by check_compression_part
theorem links13 : ∀ ins ∈ Decoded.part13, RowLink ins := by check_compression_part

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
