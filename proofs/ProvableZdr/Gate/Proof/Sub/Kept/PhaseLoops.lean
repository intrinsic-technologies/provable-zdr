import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecrypt
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsZero
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsPipe
import ProvableZdr.Gate.Proof.Machine.ForkHistoryDefs

/-! # The three store loops of `gate_phase` keep the child slot

`phaseLoops_keep`: the 18 stores of three loops of `gate_phase` keep `ACTIVE` and the child slot
(`SlotLoose.StoreKeeps`):
* the decrypt-failure wipe `0x401270`, `0x401280 .. 0x40129b` writes inside
  `[0x4510c8, 0x5510d1)` (`wipe_range`, from `Decrypt.decrypt_within`);
* the zero loop `0x4030a5 .. 0x4030c8` inside `[0x44e040, 0x451040)` (`zero_range`, from
  `Zero.zero_within`);
* the pipe-close store `0x403a1a` inside `[0x451080, 0x451098)` (`pipe_range`, from
  `Pipe.pipe_within`).

`phaseLoops_keepFd`: the same for the descriptor bytes `BssFdAddress` at every PC but
`0x403a1a`, which writes the pipe words. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-! ### The store ranges -/

/-- PID 1's selected step at `pc` changes only bytes in `[lo, hi)`. -/
def StoreRange (pc lo hi : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = pc →
    Engine.step P s (.run i) = .next u es →
    ∀ a, Control.gateByte u a ≠ Control.gateByte s a → lo ≤ a ∧ a < hi

theorem range_of_within {pc lo hi : Nat} (st : StoreWithin pc lo hi) : StoreRange pc lo hi := by
  intro h s w i u es inv active at_ step a diff
  refine Classical.byContradiction fun out => diff (st inv active at_ step a ?_)
  omega

/-- The zero loop writes inside `[0x44e040, 0x451040)`. -/
theorem zero_range : ∀ pc ∈ Zero.storePCs, StoreRange pc 0x44e040 0x451040 :=
  fun pc mem => range_of_within (Zero.zero_within pc mem)

/-! ### The child slot -/

/-- The 18 stores of the decrypt-failure wipe, the zero loop and the pipe-close loop keep
`ACTIVE` and the child slot. -/
theorem phaseLoops_keep : ∀ pc ∈ phaseLoopPCs, SlotLoose.StoreKeeps pc := by
  intro pc mem
  rcases phaseLoopPCs_split pc mem with d | z | rfl
  · exact keeps_of_within (Decrypt.decrypt_within pc d) fun a addr => by
      unfold Sub.MTruncate.ChildSlotAddress at addr
      omega
  · exact keeps_of_within (Zero.zero_within pc z) fun a addr => by
      unfold Sub.MTruncate.ChildSlotAddress at addr
      omega
  · exact keeps_of_within Pipe.pipe_within fun a addr => by
      unfold Sub.MTruncate.ChildSlotAddress at addr
      omega

/-! ### The descriptor bytes -/

/-- The stores of the wipe and the zero loop keep `ACTIVE`, the pipe words and `model_fd`. -/
theorem phaseLoops_keepFd : ∀ pc ∈ phaseLoopPCs, pc ≠ 0x403a1a →
    ∀ {h s w i u es}, Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected s →
      s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
      ∀ a, BssFdAddress a → Control.gateByte u a = Control.gateByte s a := by
  intro pc mem ne h s w i u es inv _ _ active at_ step a addr
  unfold BssFdAddress at addr
  rcases phaseLoopPCs_split pc mem with d | z | e
  · exact Decrypt.decrypt_within pc d inv active at_ step a (by omega)
  · exact Zero.zero_within pc z inv active at_ step a (by omega)
  · exact (ne e).elim

end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
