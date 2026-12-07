import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillRequestClose
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWake

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Sub.PhaseWindows Sub.Kept Sub.Pid1FdSources CallSetup Census Census.Prov

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem nonintr {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ip : s.RIP.toNat = 0x403854) : s.regValue .rax ≠ -4 := by
  obtain ⟨_,x,_,_,before,facts,sel,pc,st,cap⟩ :=
    previous (q := 0x403852) (by decide +kernel) (by decide) inv src on ip
  obtain ⟨_,y,_,_,prior,_,sel0,test,ran,cap0⟩ :=
    previous (q := 0x40384e) (by decide +kernel) (by decide) before facts sel pc
  have cmp := (test_step prior sel0 .sleep (BitVec.eq_of_toNat_eq test) ran).2.2.2
  change (StatusFlags.ofRFLAGS y.after.RFLAGS).ZF = (y.before.regValue .rax == -4) at cmp
  have flag : y.after.RFLAGS = x.before.RFLAGS := congrArg ThreadContext.RFLAGS cap0
  have word : s.regValue .rax = y.before.regValue .rax := calc
    _ = x.after.regValue .rax := (congrArg (fun t : ThreadContext => t.get .rax) cap).symm
    _ = x.before.regValue .rax := reg_kept (by decide +kernel) before sel pc st
    _ = y.after.regValue .rax := (congrArg (fun t : ThreadContext => t.get .rax) cap0).symm
    _ = y.before.regValue .rax := reg_kept (by decide +kernel) prior sel0 test ran
  have dest := (loop_run before sel (BitVec.eq_of_toNat_eq pc) st).2.2.2
  have lands := (congrArg (fun t : ThreadContext => t.RIP.toNat) cap).trans ip
  intro equal
  have cc : condHolds 4 (StatusFlags.ofRFLAGS x.before.RFLAGS) = true := by
    change (StatusFlags.ofRFLAGS x.before.RFLAGS).ZF = true
    rw [← flag,cmp,← word,equal]; rfl
  simp only [cc,ite_true] at dest
  exact (by decide : (0x40383f : BitVec 64).toNat ≠ 0x403854) ((congrArg BitVec.toNat dest).symm.trans lands)

private theorem result_bad {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ip : s.RIP.toNat = 0x403857)
    (run : Engine.step P s (.run i) = .next u es) (lands : u.RIP.toNat = 0x4057d3) :
    (s.regValue .rax).toInt < 0 ∧ (s.regValue .rax).toInt ≠ -4 := by
  obtain ⟨_,x,_,_,before,facts,sel,pc,st,cap⟩ :=
    previous (q := 0x403854) (by decide +kernel) (by decide) inv src on ip
  have flags := (Launch.testFlags_self_s_z_o
    (F4011a0P09.row403854.step before.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) st).1.flags).1
  have sign : (StatusFlags.ofRFLAGS x.after.RFLAGS).SF = (x.before.regValue .rax).msb := flags
  have fl : x.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have word : s.regValue .rax = x.before.regValue .rax := (congrArg (fun t : ThreadContext => t.get .rax) cap).symm.trans
    (reg_kept (by decide +kernel) before sel pc st)
  obtain ⟨_,_,_,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x403857) (T := 0x4057d3)
    (F := 0x40385d) (cc := 8) (d := 0x1f76) inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) run
  rw [word]
  refine ⟨BitVec.toInt_neg_of_msb_true ?_,fun h => nonintr before facts sel pc (BitVec.toInt_inj.mp h)⟩
  cases sg : (x.before.regValue .rax).msb
  · have cc : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false; rw [← fl,sign,sg]
    simp only [cc,Bool.false_eq_true,ite_false] at dest
    exact ((by decide : (0x40385d : BitVec 64).toNat ≠ 0x4057d3) ((congrArg BitVec.toNat dest).symm.trans lands)).elim
  · rfl

private def results : Row where
  anchors := [Span.at 0x40034b [0x403849]]
  live := [⟨0x40384e,0x403857,[]⟩]
  regs := [.rax]
private theorem closed : results.closed = true := by kept_closed results

/-- The branch to request cleanup follows a failed absolute sleep whose result is not EINTR. -/
theorem failed_sleep {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x403857)
    (run : Engine.step P s (.run i) = .next u es) (lands : u.RIP.toNat = 0x4057d3) :
    ∃ pre x post c n, h = pre ++ x :: post ∧ x.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.args.arg2 = 1 ∧ c.result = some n ∧ n < 0 ∧ n ≠ -4 ∧ OnlyCalls [] post := by
  obtain ⟨pre,e,_,post,i,split,prior,dec,sel,anchor,regs,_,stays,_⟩ := results.holds_regs_src closed
    (by simp [results]) rfl (by simp [results]) inv src _ (here_capture on)
    ⟨⟨0x40384e,0x403857,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,Nat.le_of_eq pc,List.nil_prefix⟩
  have ret : e.before.RIP.toNat = 0x40034b ∧ [0x403849] <+: callSites pre := by
    rcases anchor with ⟨_,p,mem,lo,hi,chain⟩ | ⟨_,bad,_⟩
    · cases List.mem_singleton.mp mem
      exact ⟨Nat.le_antisymm hi lo,chain⟩
    · cases bad
  obtain ⟨g,x,rest,c,cut,hit,who,nr,abs,res,idle⟩ := sleep_at_ret prior (src_at src split) sel ret.1 ret.2
  have st := step_at inv split
  rw [dec] at st
  have word : s.regValue .rax = e.before.regValue .rax :=
    (regs .rax (by decide)).trans (reg_kept (by decide +kernel) prior sel ret.1 st)
  have bad := result_bad inv src on pc run lands
  rw [word] at bad
  refine ⟨g,x,rest ++ e :: post,c,_,by simp [split,cut],hit,who,nr,abs,res,bad.1,bad.2,?_⟩
  intro y mem d called pid
  rcases List.mem_append.mp mem with early | later
  · exact (idle y early d called pid).elim
  · rcases List.mem_cons.mp later with rfl | tail
    · simp [Edge.call,dec] at called
    · exact calls_on_spans src split stays (by decide +kernel) y tail d called pid

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
