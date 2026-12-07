import ProvableZdr.Gate.Proof.Crypto.Entry
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate LinuxUser Prelude X86

/-- The gate's observed SysV stack or table slot loads the same word in watched RAM. -/
theorem EntryView.word {s r a n} (v : EntryView s r)
    (read : wordAt s a n) (cover : v.Covers ⟨a, 8⟩) :
    (⟨a, 8⟩ : MemoryRegion).Word64At r.external (BitVec.ofNat 64 n) := by
  apply word64_of_bytes
  exact hasBytes_of_bytesAt v.pid v.vm read v.bytes fun i =>
    cover ⟨i.val, by simpa only [littleBytes_size] using i.isLt⟩

end ProvableZdr.Gate.Proof.Crypto
