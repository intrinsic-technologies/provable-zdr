import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guard
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem guards42 : ∀ ins ∈ Decoded.part42, GuardLink ins := by check_compression_guards
theorem guards43 : ∀ ins ∈ Decoded.part43, GuardLink ins := by check_compression_guards
theorem guards44 : ∀ ins ∈ Decoded.part44, GuardLink ins := by check_compression_guards
theorem guards45 : ∀ ins ∈ Decoded.part45, GuardLink ins := by check_compression_guards
theorem guards46 : ∀ ins ∈ Decoded.part46, GuardLink ins := by check_compression_guards
theorem guards47 : ∀ ins ∈ Decoded.part47, GuardLink ins := by check_compression_guards
theorem guards48 : ∀ ins ∈ Decoded.part48, GuardLink ins := by check_compression_guards
theorem guards49 : ∀ ins ∈ Decoded.part49, GuardLink ins := by check_compression_guards
theorem guards50 : ∀ ins ∈ Decoded.part50, GuardLink ins := by check_compression_guards
theorem guards51 : ∀ ins ∈ Decoded.part51, GuardLink ins := by check_compression_guards
theorem guards52 : ∀ ins ∈ Decoded.part52, GuardLink ins := by check_compression_guards

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
