import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guard
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem guards28 : ∀ ins ∈ Decoded.part28, GuardLink ins := by check_compression_guards
theorem guards29 : ∀ ins ∈ Decoded.part29, GuardLink ins := by check_compression_guards
theorem guards30 : ∀ ins ∈ Decoded.part30, GuardLink ins := by check_compression_guards
theorem guards31 : ∀ ins ∈ Decoded.part31, GuardLink ins := by check_compression_guards
theorem guards32 : ∀ ins ∈ Decoded.part32, GuardLink ins := by check_compression_guards
theorem guards33 : ∀ ins ∈ Decoded.part33, GuardLink ins := by check_compression_guards
theorem guards34 : ∀ ins ∈ Decoded.part34, GuardLink ins := by check_compression_guards
theorem guards35 : ∀ ins ∈ Decoded.part35, GuardLink ins := by check_compression_guards
theorem guards36 : ∀ ins ∈ Decoded.part36, GuardLink ins := by check_compression_guards
theorem guards37 : ∀ ins ∈ Decoded.part37, GuardLink ins := by check_compression_guards
theorem guards38 : ∀ ins ∈ Decoded.part38, GuardLink ins := by check_compression_guards
theorem guards39 : ∀ ins ∈ Decoded.part39, GuardLink ins := by check_compression_guards
theorem guards40 : ∀ ins ∈ Decoded.part40, GuardLink ins := by check_compression_guards
theorem guards41 : ∀ ins ∈ Decoded.part41, GuardLink ins := by check_compression_guards

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
