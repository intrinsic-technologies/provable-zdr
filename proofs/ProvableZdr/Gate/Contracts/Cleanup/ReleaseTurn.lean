import ProvableZdr.Gate.Contracts.Cleanup.TerminalTurn
import ProvableZdr.Gate.Contracts.Cleanup.CountEntry
import ProvableZdr.Gate.Contracts.Cleanup.RetryBranch
import ProvableZdr.Gate.Contracts.Wire.Decision

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86Proofs

/-- Release decisions covered by their measured cleanup cuts. -/
inductive ReleaseTurn (s : KernelState) : Decision → Prop
  | terminal {d} (cut : TerminalTurn s d) : ReleaseTurn s d
  | pivot (i : StepInputs) (active : Control.selected s) (pc : s.RIP = 0x400083) : ReleaseTurn s (.run i)
  | compare (i : StepInputs) (active : Control.selected s)
      (pc : s.RIP ∈ ([0x4008ce,0x400905,0x40090a,0x400956,0x400920] : List (BitVec 64))) :
      ReleaseTurn s (.run i)
  | setup (i : StepInputs) (active : Control.selected s)
      (pc : s.RIP ∈ ([0x400094,0x400096,0x40009d] : List (BitVec 64))) : ReleaseTurn s (.run i)
  | wipeRet (i : StepInputs) (active : Control.selected s) (pc : s.RIP = 0x400082)
      (slot : stackPtr s = 0x44dff8) (word : stackTop s = 0x400094) : ReleaseTurn s (.run i)
  | cleanupRet (i : StepInputs) (active : Control.selected s) (pc : s.RIP = 0x4008e5)
      (slot : stackPtr s = 0x44dff8) (word : stackTop s = 0x40008f) : ReleaseTurn s (.run i)

/-- The postcondition is stated independently of Release so that its owner
can import this module without a dependency cycle. -/
theorem release_turn {h s w d} (inv : Invariant installed h s w) (site : siteAt h s = .cleanup)
    (cut : ReleaseTurn s d) : Engine.step P s d = .reject ∨
    ∃ u, Engine.step P s d = .next u [] ∧
      let e := Edge.mk s d u []
      Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
        (installed.nsm.observe e).1 = [] := by
  cases cut with
  | terminal turn => exact terminal_turn inv site turn
  | pivot i active pc =>
    obtain ⟨u,run,_,_,post⟩ := stop_pivot_effect inv active pc i
    exact .inr ⟨u,run,post⟩
  | compare i active pc => exact .inr (truncate_comparison_effect inv active pc i)
  | setup i active pc => exact .inr (terminal_setup_effect inv active pc i)
  | wipeRet i active pc slot word => exact .inr (wipe_return_effect inv active pc slot word i)
  | cleanupRet i active pc slot word =>
    obtain ⟨u,run,_,_,post⟩ := cleanup_return_effect inv active pc slot word i
    exact .inr ⟨u,run,post⟩


/-- The history-dependent SUB before the terminal REP and the remaining
history-independent machine cuts share the same release postcondition. -/
theorem release_turn_or_count {h s w d} (inv : Invariant installed h s w) (site : siteAt h s = .cleanup)
    (cut : ReleaseTurn s d ∨ ∃ i, d = .run i ∧ Control.selected s ∧ s.RIP = 0x4000a4 ∧
      (Operand.reg 0 : Operand 64).read s = 0 ∧ rdi.read s = 0x408000 ∧ rcx.read s = 0x554728 ∧
      s.RFLAGS.DF = 0 ∧ Control.PauseGuard h s) :
    GateCase.Quiet h s w d := by
  unfold GateCase.Quiet
  rcases cut with turn | ⟨i,rfl,active,pc,zero,dst,stop,df,guard⟩
  · rcases release_turn inv site turn with rejected | ⟨u,ran,post⟩
    · rw [rejected]; trivial
    · rw [ran]; exact post
  · obtain ⟨u,ran,post⟩ := terminal_count_effect inv active pc zero dst stop df guard i
    rw [ran]; exact post

end ProvableZdr.Gate.Proof.Cleanup
