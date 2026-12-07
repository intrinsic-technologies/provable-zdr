import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem links28 : ∀ ins ∈ Decoded.part28, RowLink ins := by check_compression_part
theorem links29 : ∀ ins ∈ Decoded.part29, RowLink ins := by check_compression_part
theorem links30 : ∀ ins ∈ Decoded.part30, RowLink ins := by check_compression_part
theorem links31 : ∀ ins ∈ Decoded.part31, RowLink ins := by check_compression_part
theorem links32 : ∀ ins ∈ Decoded.part32, RowLink ins := by check_compression_part
theorem links33 : ∀ ins ∈ Decoded.part33, RowLink ins := by check_compression_part
theorem links34 : ∀ ins ∈ Decoded.part34, RowLink ins := by check_compression_part
theorem links35 : ∀ ins ∈ Decoded.part35, RowLink ins := by check_compression_part
theorem links36 : ∀ ins ∈ Decoded.part36, RowLink ins := by check_compression_part
theorem links37 : ∀ ins ∈ Decoded.part37, RowLink ins := by check_compression_part
theorem links38 : ∀ ins ∈ Decoded.part38, RowLink ins := by check_compression_part
theorem links39 : ∀ ins ∈ Decoded.part39, RowLink ins := by check_compression_part
theorem links40 : ∀ ins ∈ Decoded.part40, RowLink ins := by check_compression_part
theorem links41 : ∀ ins ∈ Decoded.part41, RowLink ins := by check_compression_part

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
