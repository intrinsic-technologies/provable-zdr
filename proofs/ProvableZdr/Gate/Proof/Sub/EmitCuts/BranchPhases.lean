import ProvableZdr.Gate.Proof.Sub.EmitCuts.ReturnPhases
import ProvableZdr.Gate.Proof.Sub.EmitCuts.ResultGuards

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census

/-- On the branch that reinitializes the timer after an open, the sign and
errno tests refer to the same result as the last open return. -/
theorem errno_phase {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Earlier h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x40090e)
    (notMissing : s.regValue .rax ≠ -2) : (monAt installed h).session.phase = .retryTruncate := by
  have neg := negative_at_errno inv src sel pc
  have ne : (s.regValue .rax).toInt ≠ -2 := fun eq => notMissing (BitVec.eq_of_toInt_eq eq)
  have inside : ∃ p ∈ fromOpen.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400905,0x40090e,[]⟩,by decide,span_mem pc (by decide) List.nil_prefix⟩
  obtain ⟨g,a,_,i,_,cut,prior,facts,active,⟨p,mem,hp⟩,step,regs,phase,_⟩ :=
    region_before inv src (here_capture sel) inside fromOpen_closed fromOpen_quiet
  have atRet : a.before.RIP.toNat = 0x4003e8 ∧
      ([0x4008c9] <+: callSites g ∨ [0x400900] <+: callSites g) := by
    simp only [fromOpen,region,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨(rip_of_on hp).1,.inl (rip_of_on hp).2⟩
    · exact ⟨(rip_of_on hp).1,.inr (rip_of_on hp).2⟩
  have kept : s.regValue .rax = a.before.regValue .rax := (regs _ List.mem_cons_self).trans
    (Pid1FdSources.reg_kept (pc := 0x4003e8) (by decide +kernel) prior active atRet.1 step)
  rw [kept] at neg ne
  exact phase _ (.inr (.inl rfl)) (failed_return prior facts (old.prefix cut) active atRet.1 atRet.2 neg ne)

/-- The wake test reads the register from the most recent completed timer. -/
theorem wake_phase {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Earlier h) (sel : Control.selected s) (pc : s.RIP.toNat = 0x400923) :
    (monAt installed h).session.phase = if s.regValue .rax = 0 then .truncating else .retryTruncate := by
  have inside : ∃ p ∈ fromSleep.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400920,0x400923,[]⟩,by decide,span_mem pc (by decide) List.nil_prefix⟩
  obtain ⟨g,a,_,i,_,cut,prior,facts,active,⟨p,mem,hp⟩,step,regs,phase,_⟩ :=
    region_before inv src (here_capture sel) inside fromSleep_closed fromSleep_quiet
  cases List.mem_singleton.mp mem
  obtain ⟨pos,chain⟩ := rip_of_on hp
  have atRet : a.before.RIP.toNat = 0x40034b := pos
  have kept : s.regValue .rax = a.before.regValue .rax := (regs _ List.mem_cons_self).trans
    (Pid1FdSources.reg_kept (pc := 0x40034b) (by decide +kernel) prior active atRet step)
  have previous := timer_return prior facts (old.prefix cut) active atRet chain
  rw [← kept] at previous
  by_cases zero : s.regValue .rax = 0
  · rw [ite_eq_left zero]
    apply phase _ (.inl rfl)
    simpa [zero] using previous
  · rw [ite_eq_right zero]
    apply phase _ (.inr (.inl rfl))
    have nonzero : (s.regValue .rax).toInt ≠ 0 := fun eq => zero (BitVec.eq_of_toInt_eq eq)
    simpa [nonzero] using previous

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
