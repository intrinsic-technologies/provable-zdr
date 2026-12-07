import ProvableZdr.Llama2c.Musl.Stdio.FgetsCopyRange
import ProvableZdr.Llama2c.Musl.Stdio.FgetsScan

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- From the non-null memchr result the executable copies through the LF,
including the maximal tail for its 512-byte request. -/
theorem copy {c v m} {d : Nat} (room : CopyRoom c m (d+1)) (fits : d ≤ 509)
    (regs : Registers c v) (pos : word v 12 = dest c+1) (len : word v 15 = 510)
    (hit : word v 0 = first+BitVec.ofNat 64 d) (src : field m stdin 8 64 = first) (df : v[22].get 1 = 0) :
    ∃ w k, StepsLe image (4*(d+1)+25) (block 19 Fn.fgets.b19 v m) (block 21 Fn.fgets.b21 w k) ∧
      Registers c w ∧ word w 12 = dest c+1+BitVec.ofNat 64 (d+1) ∧ word w 5 = BitVec.ofNat 64 (d+1) ∧
      KeptBytes m k [(scratch c,8),(dest c+1,d+1)] ∧
      ∀ i < d+1, memByte k (dest c+1+BitVec.ofNat 64 i) = memByte m (first+BitVec.ofNat 64 i) :=
  copyBuffered room (by change d+1 ≤ 510; omega) (by decide) (by decide) regs pos len hit src df

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
