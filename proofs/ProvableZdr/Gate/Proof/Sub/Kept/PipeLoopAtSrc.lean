import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsPipeCore
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.PipeSrc

/-! # The descriptor loads of PID 1's three pipe-close loops, from the source facts

`pipe_loop_at_src`: `PipeLoopAt.pipe_loop_at` at a state with `SourceFacts`, through the
source-facts walks `loop_inv_src` (`CleanupCore`), `Pipe.pipeInvS` (`PhaseLoopsPipeCore`) and
`SlotLoops.Pipe.s_word_at_src` (`SlotLoops/PipeSrc`). This file sits below
`Machine/Invariant.lean`, so the history induction can consume it. -/

namespace ProvableZdr.Gate.Proof.Sub.Kept.LibStores
open Spec Spec.Gate LinuxUser LinuxUser.Machine

/-- `pipe_loop_at` from the source facts (`PipeLoopAt` inside the history induction). -/
theorem pipe_loop_at_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ [0x400484, 0x400696, 0x403a17]) :
    ∃ k < 6, (s.regValue .rax).toNat = 0x451080 + 4 * k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc | pc
  · have c : Loop.Clause 0x400484 (PhaseSrc.ctxOf s) := by
      have c := loop_inv_src inv src (PhaseSrc.ctxOf s)
        (Control.activeContext sel.1 sel.2)
      rwa [show (PhaseSrc.ctxOf s).RIP.toNat = 0x400484 from pc] at c
    have f : Loop.OFact (some .baseA2) (PhaseSrc.ctxOf s) :=
      Loop.source (j := .reg .baseA2) (by decide) c
    exact SlotLoops.Pipe.word_of f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2
  · exact SlotLoops.Pipe.s_word_at_src inv src sel (Or.inl pc)
  · have c := PhaseLoops.clause_at (PhaseLoops.Pipe.pipeInvS inv src) sel
    rw [pc] at c
    have g : PhaseLoops.Pipe.PG .st (PhaseLoops.vals (Pid1Entries.Tail.ctxOf s)) :=
      PhaseLoops.sourceReg (tbl := PhaseLoops.Pipe.pipeTable) (by decide) c
    simp only [PhaseLoops.Pipe.PG, PhaseLoops.vals] at g
    have ga : (s.regValue .rax).toNat = Pid1Entries.Tail.rv (Pid1Entries.Tail.ctxOf s) .rax := rfl
    rw [ga]
    exact SlotLoops.Pipe.word_of g.2.1 g.2.2.1 g.2.2.2.2

end ProvableZdr.Gate.Proof.Sub.Kept.LibStores
