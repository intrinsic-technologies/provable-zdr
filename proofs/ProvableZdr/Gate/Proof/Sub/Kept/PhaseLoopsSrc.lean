import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecryptSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsZeroSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsPipeCore
import ProvableZdr.Gate.Proof.Sub.Kept.FdStepCore
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

/-! # Source-state bounds for the decrypt-failure wipe, zero loop, and pipe-close store -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup WriteCensus
open Pid1Entries.Tail (ctxOf rv)

namespace Pipe

/-- `movl $-1,(%rax)` at `0x403a1a` writes inside `[0x451080, 0x451098)`. -/
theorem pipe_withinS : StoreWithinOf SourceFacts 0x403a1a 0x451080 0x451098 :=
  within_regDisp_of W4011a0P10.write403a1a (fun {h s w} inv sf active at_ => by
    have c := clause_at (pipeInvS inv sf) active
    rw [at_] at c
    have g : PG .st (vals (ctxOf s)) := sourceReg (tbl := pipeTable) (by decide) c
    simp only [PG, vals] at g
    have ga : (gpr64 s 0).toNat = rv (ctxOf s) .rax := rfl
    show 0x451080 ≤ (gpr64 s 0).toNat + 0 ∧ (gpr64 s 0).toNat + 0 + 4 ≤ 0x451098
    rw [ga]
    omega) (by decide)

end Pipe

def phaseLoopPCs : List Nat := [0x401270, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f,
  0x401293, 0x401297, 0x40129b, 0x4030a5, 0x4030aa, 0x4030af, 0x4030b4, 0x4030b9, 0x4030be,
  0x4030c3, 0x4030c8, 0x403a1a]

theorem phaseLoopPCs_split : ∀ pc ∈ phaseLoopPCs,
    pc ∈ Decrypt.storePCs ∨ pc ∈ Zero.storePCs ∨ pc = 0x403a1a := by
  decide

theorem phaseLoops_keepS : ∀ pc ∈ phaseLoopPCs, StoreKeepsS pc := by
  intro pc mem h s w i u es inv src sel ip step a addr
  unfold Sub.MTruncate.ChildSlotAddress at addr
  rcases phaseLoopPCs_split pc mem with decrypt | zero | rfl
  · exact Decrypt.decrypt_withinS pc decrypt inv src sel ip step a (by omega)
  · exact Zero.zero_withinS pc zero inv src sel ip step a (by omega)
  · exact Pipe.pipe_withinS inv src sel ip step a (by omega)

theorem phaseLoops_keepFdS : ∀ pc ∈ phaseLoopPCs, pc ≠ 0x403a1a → FdStoreKeepsS pc := by
  intro pc mem ne h s w i u es inv src sel ip step a addr
  unfold BssFdAddress at addr
  rcases phaseLoopPCs_split pc mem with decrypt | zero | rfl
  · exact Decrypt.decrypt_withinS pc decrypt inv src sel ip step a (by omega)
  · exact Zero.zero_withinS pc zero inv src sel ip step a (by omega)
  · exact (ne rfl).elim

end ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoops
