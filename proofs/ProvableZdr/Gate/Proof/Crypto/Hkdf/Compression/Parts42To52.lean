import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem links42 : ∀ ins ∈ Decoded.part42, RowLink ins := by check_compression_part
theorem links43 : ∀ ins ∈ Decoded.part43, RowLink ins := by check_compression_part
theorem links44 : ∀ ins ∈ Decoded.part44, RowLink ins := by check_compression_part
theorem links45 : ∀ ins ∈ Decoded.part45, RowLink ins := by check_compression_part
theorem links46 : ∀ ins ∈ Decoded.part46, RowLink ins := by check_compression_part
theorem links47 : ∀ ins ∈ Decoded.part47, RowLink ins := by check_compression_part
theorem links48 : ∀ ins ∈ Decoded.part48, RowLink ins := by check_compression_part
theorem links49 : ∀ ins ∈ Decoded.part49, RowLink ins := by check_compression_part
theorem links50 : ∀ ins ∈ Decoded.part50, RowLink ins := by check_compression_part
theorem links51 : ∀ ins ∈ Decoded.part51, RowLink ins := by check_compression_part
theorem links52 : ∀ ins ∈ Decoded.part52, RowLink ins := by check_compression_part

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
