import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillRequestOrigin
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillResult
import ProvableZdr.Gate.Census.Rows.F4011a0P10

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Sub.Kept Sub.Pid1FdSources CallSetup Census Census.Prov

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private def result : Row where
  anchors := [Span.at 0x400297 [0x403860]]
  live := [Span.at 0x403865]
  regs := [.rax]
private theorem resultClosed : result.closed = true := by kept_closed result

private theorem at_test {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x403865) : s.regValue .rax = 0 ∨ s.regValue .rax = -3 := by
  obtain ⟨pre,e,_,post,i,split,prior,dec,sel,anchor,regs,_,_,_⟩ :=
    result.holds_regs_src resultClosed (by simp [result]) rfl (by simp [result]) inv src _ (here_capture on)
      ⟨Span.at 0x403865,by decide,Nat.le_of_eq pc.symm,Nat.le_of_eq pc,List.nil_prefix⟩
  have ret : e.before.RIP.toNat = 0x400297 := by
    rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · cases List.mem_singleton.mp mem
      exact Nat.le_antisymm hi lo
    · cases bad
  have st := step_at inv split
  rw [dec] at st
  have word : s.regValue .rax = e.before.regValue .rax :=
    (regs .rax (by decide)).trans (reg_kept (by decide +kernel) prior sel ret st)
  rw [word]
  exact kill_ret_value prior (src_at src split) sel ret

private theorem at_cmp {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x40386a) : s.regValue .rax = -3 := by
  obtain ⟨_,x,_,_,before,facts,sel,ip,ran,cap⟩ :=
    previous (q := 0x403868) (by decide +kernel) (by decide) inv src on pc
  obtain ⟨_,y,_,_,prior,sf,sel0,test,st,cap0⟩ :=
    previous (q := 0x403865) (by decide +kernel) (by decide) before facts sel ip
  have zf := (Launch.testFlags_self_s_z_o
    (F4011a0P09.row403865.step prior.endpoint.refined.machine sel0 (BitVec.eq_of_toNat_eq test) st).1.flags).2.1
  change (StatusFlags.ofRFLAGS y.after.RFLAGS).ZF = (y.before.regValue .rax == 0) at zf
  have word : s.regValue .rax = y.before.regValue .rax := calc
    _ = x.after.regValue .rax := (congrArg (fun t : ThreadContext => t.get .rax) cap).symm
    _ = x.before.regValue .rax := reg_kept (by decide +kernel) before sel ip ran
    _ = y.after.regValue .rax := (congrArg (fun t : ThreadContext => t.get .rax) cap0).symm
    _ = y.before.regValue .rax := reg_kept (by decide +kernel) prior sel0 test st
  rw [word]
  apply (at_test prior sf sel0 test).resolve_left
  intro zero
  have flag : y.after.RFLAGS = x.before.RFLAGS := congrArg ThreadContext.RFLAGS cap0
  have cc : condHolds 4 (StatusFlags.ofRFLAGS x.before.RFLAGS) = true := by
    change (StatusFlags.ofRFLAGS x.before.RFLAGS).ZF = true
    rw [← flag,zf,zero]; rfl
  obtain ⟨_,_,_,dest⟩ := Sub.MTruncate.jcc8_exec (p := 0x403868) (T := 0x403874)
    (F := 0x40386a) (cc := 4) (d := 10) before.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq ip)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) ran
  simp only [cc,ite_true] at dest
  have landed := (congrArg (fun t : ThreadContext => t.RIP.toNat) cap).trans pc
  exact (by decide : (0x403874 : BitVec 64).toNat ≠ 0x40386a) ((congrArg BitVec.toNat dest).symm.trans landed)

/-- The only return reaching the comparison is ESRCH, so JNE cannot branch into cleanup. -/
theorem no_second_kill {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ip : s.RIP.toNat = 0x40386e)
    (run : Engine.step P s (.run i) = .next u es) (lands : u.RIP.toNat = 0x4057d3) : False := by
  obtain ⟨_,x,_,_,before,facts,sel,pc,st,cap⟩ :=
    previous (q := 0x40386a) (by decide +kernel) (by decide) inv src on ip
  have hcmp := (F4011a0P10.row40386a.step before.endpoint.refined.machine sel (BitVec.eq_of_toNat_eq pc) st).1.flags.2.2.2.1
  have val := at_cmp before facts sel pc
  change (StatusFlags.ofRFLAGS x.after.RFLAGS).ZF = (cmpSpec (x.before.regValue .rax) (-3)).ZF at hcmp
  rw [val] at hcmp
  have flag : x.after.RFLAGS = s.RFLAGS := congrArg ThreadContext.RFLAGS cap
  have cc : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
    change (!(StatusFlags.ofRFLAGS s.RFLAGS).ZF) = false
    rw [← flag,hcmp]; decide
  obtain ⟨_,_,_,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x40386e) (T := 0x4057d3)
    (F := 0x403874) (cc := 5) (d := 0x1f5f) inv.endpoint.refined.machine on (BitVec.eq_of_toNat_eq ip)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) run
  simp only [cc,Bool.false_eq_true,ite_false] at dest
  exact (by decide : (0x403874 : BitVec 64).toNat ≠ 0x4057d3) ((congrArg BitVec.toNat dest).symm.trans lands)

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
