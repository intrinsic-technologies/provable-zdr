import ProvableZdr.Spec.Gate.Trace

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser ProvableZdr.Spec.Gate

theorem low_pid {arg : BitVec 64} {tid : Tid} (hi : tid.val < pidMaxLimit)
    (reg : arg = BitVec.ofNat 64 tid.val) : (⟨(arg.setWidth 32).toNat⟩ : Tid) = tid := by
  rcases tid with ⟨n⟩
  dsimp only at hi reg
  have fits : n < 2^32 := Nat.lt_trans hi (by decide)
  have fits64 : n < 2^64 := Nat.lt_trans fits (by decide)
  simp [reg, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits64, Nat.mod_eq_of_lt fits]

end ProvableZdr.Gate.Contracts.Sink
