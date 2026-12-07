import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guard
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem guards14 : ∀ ins ∈ Decoded.part14, GuardLink ins := by check_compression_guards
theorem guards15 : ∀ ins ∈ Decoded.part15, GuardLink ins := by check_compression_guards
theorem guards16 : ∀ ins ∈ Decoded.part16, GuardLink ins := by check_compression_guards
theorem guards17 : ∀ ins ∈ Decoded.part17, GuardLink ins := by check_compression_guards
theorem guards18 : ∀ ins ∈ Decoded.part18, GuardLink ins := by check_compression_guards
theorem guards19 : ∀ ins ∈ Decoded.part19, GuardLink ins := by check_compression_guards
theorem guards20 : ∀ ins ∈ Decoded.part20, GuardLink ins := by check_compression_guards
theorem guards21 : ∀ ins ∈ Decoded.part21, GuardLink ins := by check_compression_guards
theorem guards22 : ∀ ins ∈ Decoded.part22, GuardLink ins := by check_compression_guards
theorem guards23 : ∀ ins ∈ Decoded.part23, GuardLink ins := by check_compression_guards
theorem guards24 : ∀ ins ∈ Decoded.part24, GuardLink ins := by check_compression_guards
theorem guards25 : ∀ ins ∈ Decoded.part25, GuardLink ins := by check_compression_guards
theorem guards26 : ∀ ins ∈ Decoded.part26, GuardLink ins := by check_compression_guards
theorem guards27 : ∀ ins ∈ Decoded.part27, GuardLink ins := by check_compression_guards

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
