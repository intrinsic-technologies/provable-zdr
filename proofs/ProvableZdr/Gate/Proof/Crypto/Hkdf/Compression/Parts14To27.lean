import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem links14 : ∀ ins ∈ Decoded.part14, RowLink ins := by check_compression_part
theorem links15 : ∀ ins ∈ Decoded.part15, RowLink ins := by check_compression_part
theorem links16 : ∀ ins ∈ Decoded.part16, RowLink ins := by check_compression_part
theorem links17 : ∀ ins ∈ Decoded.part17, RowLink ins := by check_compression_part
theorem links18 : ∀ ins ∈ Decoded.part18, RowLink ins := by check_compression_part
theorem links19 : ∀ ins ∈ Decoded.part19, RowLink ins := by check_compression_part
theorem links20 : ∀ ins ∈ Decoded.part20, RowLink ins := by check_compression_part
theorem links21 : ∀ ins ∈ Decoded.part21, RowLink ins := by check_compression_part
theorem links22 : ∀ ins ∈ Decoded.part22, RowLink ins := by check_compression_part
theorem links23 : ∀ ins ∈ Decoded.part23, RowLink ins := by check_compression_part
theorem links24 : ∀ ins ∈ Decoded.part24, RowLink ins := by check_compression_part
theorem links25 : ∀ ins ∈ Decoded.part25, RowLink ins := by check_compression_part
theorem links26 : ∀ ins ∈ Decoded.part26, RowLink ins := by check_compression_part
theorem links27 : ∀ ins ∈ Decoded.part27, RowLink ins := by check_compression_part

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
