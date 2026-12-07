import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsPipeCore

/-! # The pipe-close loop's load `0x403a17`

`movslq (%rax),%rdi` at `0x403a17` is reached from `0x4039f7`, `0x403a15` and `0x403a5f` (one
kernel check), which keep `rax`. At each, the walk `PhaseLoops.Pipe.pipeTable` (from the source
facts, `pipeInvS`) has the shape `.st`: `0x451080 ≤ rax ≤ 0x451094`, a word of `SESSION.pipes`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

def pipeSrcs : List Nat := [0x4039f7, 0x403a15, 0x403a5f]

set_option maxRecDepth 65536 in
private theorem rows_a17 : All.allEntries.all (notInto pipeSrcs [0x403a17]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_a17 : All.allEntries.all (contNotInto [0x403a17]) = true := by
  decide +kernel

private theorem pipeSrcs_ok : ∀ pc ∈ pipeSrcs,
    PhaseLoops.Pipe.pipeTable.lookup pc = some (.reg .st) ∧ keepsAt .rax pc = true := by
  decide +kernel

/-- `0x451080 ≤ rax ≤ 0x451094` at `0x403a17`. -/
theorem RunAfter.rax_a17 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x403a17) :
    0x451080 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat ≤ 0x451094 := by
  have m := r.prev_of_into rows_a17 conts_a17 (by rw [at_]; exact List.mem_singleton_self _)
  obtain ⟨look, keeps⟩ := pipeSrcs_ok _ m
  have c := PhaseLoops.clause_at (PhaseLoops.Pipe.pipeInvS r.inv r.src) r.on
  have g : PhaseLoops.Pipe.PG .st (PhaseLoops.vals (Pid1Entries.Tail.ctxOf s)) :=
    PhaseLoops.sourceReg (tbl := PhaseLoops.Pipe.pipeTable) look c
  simp only [PhaseLoops.Pipe.PG, PhaseLoops.vals] at g
  have ga : (s.regValue .rax).toNat = Pid1Entries.Tail.rv (Pid1Entries.Tail.ctxOf s) .rax := rfl
  rw [keeps_step r.inv r.on r.step keeps, ga]
  exact ⟨g.2.1, g.2.2.1⟩

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
