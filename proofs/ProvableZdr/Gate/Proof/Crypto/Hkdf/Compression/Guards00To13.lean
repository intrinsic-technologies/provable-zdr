import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Guard
import Hkdf.Proofs.Common.SHA256.Compression.Decoded

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] CryptoBridge.bodyBindings

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem guards00 : ∀ ins ∈ Decoded.part00, GuardLink ins := by check_compression_guards
theorem guards01 : ∀ ins ∈ Decoded.part01, GuardLink ins := by check_compression_guards
theorem guards02 : ∀ ins ∈ Decoded.part02, GuardLink ins := by check_compression_guards
theorem guards03 : ∀ ins ∈ Decoded.part03, GuardLink ins := by check_compression_guards
theorem guards04 : ∀ ins ∈ Decoded.part04, GuardLink ins := by check_compression_guards
theorem guards05 : ∀ ins ∈ Decoded.part05, GuardLink ins := by check_compression_guards
theorem guards06 : ∀ ins ∈ Decoded.part06, GuardLink ins := by check_compression_guards
theorem guards07 : ∀ ins ∈ Decoded.part07, GuardLink ins := by check_compression_guards
theorem guards08 : ∀ ins ∈ Decoded.part08, GuardLink ins := by check_compression_guards
theorem guards09 : ∀ ins ∈ Decoded.part09, GuardLink ins := by check_compression_guards
theorem guards10 : ∀ ins ∈ Decoded.part10, GuardLink ins := by check_compression_guards
theorem guards11 : ∀ ins ∈ Decoded.part11, GuardLink ins := by check_compression_guards
theorem guards12 : ∀ ins ∈ Decoded.part12, GuardLink ins := by check_compression_guards
theorem guards13 : ∀ ins ∈ Decoded.part13, GuardLink ins := by check_compression_guards

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
