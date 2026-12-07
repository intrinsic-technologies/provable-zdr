import Crypto.RawPrefix
import P256.Proofs.Common.Memory.Copy.Movsb
import P256.Proofs.Common.Instructions.RepMovsqAny.Execution

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs

private theorem copyPrefix [Bindings] (b : ReturnBoundary) (width : Nat) (valid : RamState → Nat → Prop)
    (step : ∀ s k, valid s (k+2) → s.RIP ≠ b.rip →
      ∃ t, Advances b 1 s t ∧ valid t (k+1) ∧ t.RIP = s.RIP ∧
        rsi.read t = rsi.read s + BitVec.ofNat 64 width ∧ rdi.read t = rdi.read s + BitVec.ofNat 64 width)
    {s : RamState} {j remaining : Nat} (h : valid s (j+remaining+1)) (away : s.RIP ≠ b.rip) :
    _root_.Crypto.RawPrefix b s j fun t => valid t (remaining+1) ∧ t.RIP = s.RIP ∧
      rsi.read t = rsi.read s + BitVec.ofNat 64 (width*j) ∧
      rdi.read t = rdi.read s + BitVec.ofNat 64 (width*j) := by
  induction j generalizing s with
  | zero => exact ⟨s, (advances_zero _ _ _).mpr rfl, by simpa using h, rfl, by simp, by simp⟩
  | succ j ih =>
    have inv : valid s ((j+remaining)+2) := by rwa [show (j+remaining)+2 = j.succ+remaining+1 by omega]
    obtain ⟨t, first, next, ip, src, dst⟩ := step s (j+remaining) inv away
    obtain ⟨u, rest, endInv, ip', src', dst'⟩ := ih next (ip ▸ away)
    refine ⟨u, (Nat.add_comm 1 j) ▸ first.trans rest, endInv, ip'.trans ip, ?_, ?_⟩
    all_goals simp only [src', dst', src, dst, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ,
      Nat.add_comm width (width*j)]

open P256.Proofs.Common.Memory.Copy.Movsb in
/-- Every positive REP MOVSB iteration has the raw loop guard and the source
and destination at the exact byte offset, including iterations at equal RIP. -/
theorem movsb_prefix [inst : Bindings] (stride : Prelude.UnitStringStride inst) {b : ReturnBoundary}
    {s : RamState} {j remaining : Nat} (h : ReadyRepMovsbLoop s (j+remaining+1)) (away : s.RIP ≠ b.rip) :
    _root_.Crypto.RawPrefix b s j fun t => ReadyRepMovsbLoop t (remaining+1) ∧ t.RIP = s.RIP ∧
      rsi.read t = rsi.read s + BitVec.ofNat 64 j ∧ rdi.read t = rdi.read s + BitVec.ofNat 64 j := by
  apply (copyPrefix b 1 ReadyRepMovsbLoop ?_ h away).map
  · intro t facts
    simpa only [Nat.one_mul] using facts
  · intro t k inv notReturn
    have ip : (repMovsbAfter t).RIP = t.RIP := by
      rw [repMovsbAfter_rip t inv.ready.msr, inv.counter]
      simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := k+1) (by omega) (by have := inv.srcLow; omega), ↓reduceIte]
    exact ⟨_, Advances.of_step (inv.step stride (by omega)) (.inl (ip ▸ notReturn)), inv.next, ip,
      repMovsbAfter_rsi t, repMovsbAfter_rdi t⟩

open P256.Proofs.Common.Instructions in
/-- Every positive REP MOVSQ iteration carries the quadword loop invariant
and the same physical offset in both operands. -/
theorem movsq_prefix [inst : Bindings] (stride : Prelude.UnitStringStride inst) {b : ReturnBoundary}
    {s : RamState} {j remaining : Nat} (h : RepMovsqAny.ReadyRepLoop 0x48 s (j+remaining+1)) (away : s.RIP ≠ b.rip) :
    _root_.Crypto.RawPrefix b s j fun t => RepMovsqAny.ReadyRepLoop 0x48 t (remaining+1) ∧ t.RIP = s.RIP ∧
      rsi.read t = rsi.read s + BitVec.ofNat 64 (8*j) ∧ rdi.read t = rdi.read s + BitVec.ofNat 64 (8*j) := by
  apply copyPrefix b 8 (RepMovsqAny.ReadyRepLoop 0x48) ?_ h away
  intro t k inv notReturn
  have ip : (repMovsqAfter t).RIP = t.RIP := by
    rw [repMovsqAfter_rip t inv.ready.msr, inv.counter]
    simp only [ofNat_succ_sub_one, ofNat_ne_zero (c := k+1) (by omega) (by have := inv.srcLow; omega), ↓reduceIte]
  exact ⟨_, Advances.of_step (inv.step stride (by simp [RexWPrefix]) (by omega)) (.inl (ip ▸ notReturn)), inv.next, ip,
    repMovsqAfter_rsi t, repMovsqAfter_rdi t⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
