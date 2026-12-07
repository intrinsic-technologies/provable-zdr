import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillRequestOrigin
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.CloseSuccess
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.BranchSteps

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Sub.PhaseWindows Sub.Kept Sub.Pid1FdSources CallSetup Census

inductive PipeClose | first | second | third

namespace PipeClose
def caller : PipeClose → Nat | .first => 0x4037d9 | .second => 0x4037fd | .third => 0x403821
def test : PipeClose → Test | .first => .close1 | .second => .close2 | .third => .close3
def branch : PipeClose → Br | .first => .close1 | .second => .close2 | .third => .close3

private def resultRow (k : PipeClose) : Row where
  anchors := [Span.at 0x400234 [k.caller]]
  live := [Span.at k.test.pc.toNat]
  regs := [.rax]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private theorem resultClosed (k : PipeClose) : (resultRow k).closed = true := by
  cases k <;> kept_closed resultRow

private theorem nonnegative (k : PipeClose) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = k.test.pc.toNat) : 0 ≤ (s.regValue .rax).toInt := by
  obtain ⟨pre,e,_,post,i,split,prior,dec,sel,anchor,regs,_,_,_⟩ :=
    (resultRow k).holds_regs_src (resultClosed k) (by simp [resultRow]) rfl (by simp [resultRow]) inv src
      _ (here_capture on) ⟨Span.at k.test.pc.toNat,by simp [resultRow],Nat.le_of_eq pc.symm,Nat.le_of_eq pc,List.nil_prefix⟩
  have ret : e.before.RIP.toNat = 0x400234 ∧ [k.caller] <+: callSites pre := by
    rcases anchor with ⟨_,p,mem,lo,hi,chain⟩ | ⟨_,bad,_⟩
    · cases List.mem_singleton.mp mem
      exact ⟨Nat.le_antisymm hi lo,chain⟩
    · cases bad
  have st := step_at inv split
  rw [dec] at st
  have word := (regs .rax (by simp [resultRow])).trans (reg_kept (by decide +kernel) prior sel ret.1 st (reg := .rax))
  change s.regValue .rax = _ at word
  rw [word]
  apply parentCloseSuccess prior (src_at src split) sel (BitVec.eq_of_toNat_eq ret.1)
  cases k with
  | first => exact .inl ret.2
  | second => exact .inr (.inl ret.2)
  | third => exact .inr (.inr ret.2)

theorem no_error (k : PipeClose) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = k.branch.pc.toNat) (run : Engine.step P s (.run i) = .next u es)
    (lands : u.RIP.toNat = 0x4057d3) : False := by
  obtain ⟨_,x,_,_,before,facts,sel,ip,st,cap⟩ := previous (q := k.test.pc.toNat)
    (by cases k <;> decide +kernel) (by cases k <;> decide) inv src on pc
  have flags := (test_step before sel k.test (BitVec.eq_of_toNat_eq ip) st).2.2.2
  have sign : (StatusFlags.ofRFLAGS x.after.RFLAGS).SF = (x.before.regValue .rax).msb := by
    cases k <;> exact flags.1
  have eq : x.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have nonneg := k.nonnegative before facts sel ip
  have noSign : (x.before.regValue .rax).msb = false := by
    cases sg : (x.before.regValue .rax).msb
    · rfl
    · exact (Int.not_lt.mpr nonneg (BitVec.toInt_neg_of_msb_true sg)).elim
  have dest := (br_run k.branch inv on (BitVec.eq_of_toNat_eq pc) run).2.2.2
  have no : condHolds k.branch.cc (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
    have cc : k.branch.cc = 8 := by cases k <;> rfl
    rw [cc,← eq]
    exact sign.trans noSign
  simp only [no, Bool.false_eq_true, ite_false] at dest
  have off : k.branch.fall.toNat ≠ 0x4057d3 := by cases k <;> decide
  exact off ((congrArg BitVec.toNat dest).symm.trans lands)

end PipeClose
end ProvableZdr.Gate.Proof.QuietRest.ParentKill
