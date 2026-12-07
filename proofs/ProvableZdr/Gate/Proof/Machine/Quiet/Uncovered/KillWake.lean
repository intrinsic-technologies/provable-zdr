import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillSleepReturn
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillOrigin
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open Sub.Kept Sub.Pid1FdSources CallSetup Census Census.Prov

private def afterSleep : Row where
  anchors := [Span.at 0x40034b [0x403849]]
  live := [⟨0x40384e,0x40385d,[]⟩]
  regs := [.rax]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
private theorem afterSleep_closed : afterSleep.closed = true := by kept_closed afterSleep

private theorem nonnegative_at_move {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = 0x40385d) : 0 ≤ (s.regValue .rax).toInt := by
  obtain ⟨_,x,_,_,before,facts,on,from_,run,cap⟩ :=
    previous (q := 0x403857) (by decide +kernel) (by decide) inv src sel ip
  obtain ⟨_,gpr,_,dest⟩ := Sub.MTruncate.jcc32_exec (p := 0x403857) (T := 0x4057d3)
    (F := 0x40385d) (cc := 8) (d := 0x1f76) before.endpoint.refined.machine on (BitVec.eq_of_toNat_eq from_)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) run
  have landed : x.after.RIP.toNat = 0x40385d := (congrArg (fun ctx : ThreadContext => ctx.RIP.toNat) cap).trans ip
  have clear : (StatusFlags.ofRFLAGS x.before.RFLAGS).SF = false := by
    cases sf : (StatusFlags.ofRFLAGS x.before.RFLAGS).SF
    · rfl
    · have cond : condHolds 8 (StatusFlags.ofRFLAGS x.before.RFLAGS) = true := sf
      simp only [cond, ↓reduceIte] at dest
      rw [dest] at landed
      contradiction
  obtain ⟨_,y,_,_,prior,_,active,test,ran,same⟩ :=
    previous (q := 0x403854) (by decide +kernel) (by decide) before facts on from_
  have ef := (F4011a0P09.row403854.step prior.endpoint.refined.machine active (BitVec.eq_of_toNat_eq test) ran).1
  have sign : (StatusFlags.ofRFLAGS y.after.RFLAGS).SF = (y.before.regValue .rax).msb := (Launch.testFlags_self_s_z_o ef.flags).1
  have kept : y.after.regValue .rax = y.before.regValue .rax := ef.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  have regY : y.after.regValue .rax = x.before.regValue .rax := congrArg (fun ctx : ThreadContext => ctx.get .rax) same
  have regX : x.after.regValue .rax = s.regValue .rax := congrArg (fun ctx : ThreadContext => ctx.get .rax) cap
  rw [← regX, Sub.MTruncate.reg_of_gpr gpr, ← regY, kept]
  apply BitVec.toInt_nonneg_of_msb_false
  have flags : y.after.RFLAGS = x.before.RFLAGS := congrArg ThreadContext.RFLAGS same
  rw [← sign, flags]
  exact clear

/-- The successful return immediately preceding the deadline kill came from an absolute
clock_nanosleep. No later edge completed a PID-1 call. -/
theorem deadline_wake {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40385d) :
    ∃ pre x post c, h = pre ++ x :: post ∧ x.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.args.arg2 = 1 ∧ c.result = some 0 ∧ OnlyCalls [] post := by
  obtain ⟨pre,e,_,post,i,split,prior,run,on,anchor,regs,_,stays,_⟩ := afterSleep.holds_regs_src
    afterSleep_closed (by simp [afterSleep]) rfl (by simp [afterSleep]) inv src _ (here_capture sel)
    ⟨⟨0x40384e,0x40385d,[]⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  have atRet : e.before.RIP.toNat = 0x40034b ∧ [0x403849] <+: callSites pre := by
    rcases anchor with ⟨_,p,mem,lo,hi,chain⟩ | ⟨_,bad,_⟩
    · cases List.mem_singleton.mp mem
      exact ⟨Nat.le_antisymm hi lo,chain⟩
    · cases bad
  obtain ⟨g,x,rest,c,cut,called,who,nr,abs,res,none_⟩ := sleep_at_ret prior (src_at src split) on atRet.1 atRet.2
  have step := step_at inv split
  rw [run] at step
  have word : s.regValue .rax = e.before.regValue .rax := (regs .rax (by decide)).trans (reg_kept (by decide +kernel) prior on atRet.1 step (reg := .rax))
  have gcut : h = g ++ x :: (rest ++ e :: post) := by simp [split,cut]
  have info := src_at src gcut
  have nonneg := nonnegative_at_move inv src sel pc
  rw [word] at nonneg
  have zero := (Sub.SealSite.pid1_sleep_result info.machine info.extra.stop (step_at inv gcut)
    called who nr res).resolve_right (Int.not_lt.mpr nonneg)
  refine ⟨g,x,rest ++ e :: post,c,gcut,called,who,nr,abs,zero ▸ res,?_⟩
  intro y mem d hit pid
  rcases List.mem_append.mp mem with early | later
  · exact (none_ y early d hit pid).elim
  · rcases List.mem_cons.mp later with rfl | tail
    · simp [Edge.call,run] at hit
    · exact calls_on_spans src split stays (by decide +kernel) y tail d hit pid

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
