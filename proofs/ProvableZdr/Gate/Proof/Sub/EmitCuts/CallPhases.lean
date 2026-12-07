import ProvableZdr.Gate.Proof.Sub.EmitCuts.BranchPhases

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census

private theorem at_sleep {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Earlier h) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400349) (stack : [0x400951] <+: callSites h) :
    (monAt installed h).session.phase = .retryTruncate := by
  have inside : ∃ p ∈ timerSetup.live, onSpan h ctx p :=
    ⟨⟨0x400330,0x400349,[0x400951]⟩,by decide,span_mem pc (by decide) stack⟩
  obtain ⟨g,a,_,_,_,cut,prior,facts,sel,⟨p,mem,hp⟩,step,_,phase,range⟩ :=
    region_before inv src here inside timerSetup_closed timerSetup_quiet
  apply phase _ (.inr (.inl rfl))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have ip : a.before.RIP.toNat = 0x40090e := (rip_of_on hp).1
    obtain ⟨on,_,landed⟩ := ResultTest.branch .errno prior facts sel ip step
    apply errno_phase prior facts (old.prefix cut) sel ip
    intro eq
    exact off_after (pc := 0x400910) on range (by decide +kernel) (by decide +kernel)
      (by simpa [ResultTest.take,ResultTest.fall,eq] using landed)
  · have ip : a.before.RIP.toNat = 0x400923 := (rip_of_on hp).1
    obtain ⟨on,_,landed⟩ := ResultTest.branch .wake prior facts sel ip step
    have nonzero : a.before.regValue .rax ≠ 0 := by
      intro eq
      exact off_after (pc := 0x400900) on range (by decide +kernel) (by decide +kernel)
        (by simpa [ResultTest.take,ResultTest.target,eq] using landed)
    exact (wake_phase prior facts (old.prefix cut) sel ip).trans (ite_eq_right nonzero)
  · have ip : a.before.RIP.toNat = 0x400970 := (rip_of_on hp).1
    exact (CleanupReturn.no_remainder_copy prior facts sel (by omega) (by omega)).elim

private theorem at_reopen {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : Earlier h) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4003e6) (stack : [0x400900] <+: callSites h) :
    (monAt installed h).session.phase = .truncating := by
  have inside : ∃ p ∈ reopenSetup.live, onSpan h ctx p :=
    ⟨⟨0x4003d0,0x4003e6,[0x400900]⟩,by decide,span_mem pc (by decide) stack⟩
  obtain ⟨g,a,_,_,_,cut,prior,facts,sel,⟨p,mem,hp⟩,step,_,phase,range⟩ :=
    region_before inv src here inside reopenSetup_closed reopenSetup_quiet
  cases List.mem_singleton.mp mem
  have ip : a.before.RIP.toNat = 0x400923 := (rip_of_on hp).1
  obtain ⟨on,_,landed⟩ := ResultTest.branch .wake prior facts sel ip step
  have zero : a.before.regValue .rax = 0 := by
    apply Classical.byContradiction
    intro nonzero
    exact off_after (pc := 0x400925) on range (by decide +kernel) (by decide +kernel)
      (by change a.after.RIP = if a.before.regValue .rax == 0 then _ else _ at landed
          rw [beq_eq_false_iff_ne.mpr nonzero] at landed
          exact landed)
  exact phase _ (.inl rfl) (by simpa [zero] using wake_phase prior facts (old.prefix cut) sel ip)

/-- Each loop iteration reaches its next syscall with the phase set by its
previous result. The return witnesses strictly shorten the archived history. -/
theorem at_calls {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : AtCalls h s := by
  suffices ∀ n, ∀ {g t v}, g.length = n → Invariant installed g t v → SourceFacts g t → AtCalls g t from
    this _ rfl inv src
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g t v len prior facts
    have old : Earlier g := by
      intro hist st cur lt
      exact ih hist.length (len ▸ lt) rfl
    exact ⟨fun _ => at_sleep prior facts old,fun _ => at_reopen prior facts old⟩

theorem timerPhase : CleanupReturn.TimerPhase := by
  intro h s w task entry inv src site hit carry nr
  obtain ⟨pc,stack⟩ := CleanupReturn.cleanup_sleep_position inv src site hit carry nr
  exact (at_calls inv src).sleep _ (.inr ⟨_,_,hit,carry,rfl⟩) pc stack

/-- The cleanup control table has exactly two callers of the truncating open wrapper. -/
theorem open_phase {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s) (target : MachineInv u)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 2) :
    (monAt installed h).session.phase ≠ .retryTruncate ∧ (monAt installed h).session.phase ≠ .paused := by
  have src := inv.sourceFacts
  obtain ⟨a,rfl⟩ := Cleanup.C1.openReply inv mi target site step emit issued nr
  obtain ⟨_,flags,_⟩ := Pid1OpenSites.Launch.openCallArgs_of (fun inv => parts_of_src inv.sourceFacts)
    (fun inv => inv.sourceFacts) inv mi target site step emit issued nr
  obtain ⟨t,en,found,carry,num,args,_⟩ := MTruncate.pid1_record_entry issued.observed issued.parent
  have pc := (privconst% ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncatePosition
    ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop.flagsAt) src found carry (num.symm.trans nr) (args ▸ flags)
  have ret := (Pid1FdSources.complete_row src.machine found carry 0).2
  rw [pc] at ret
  have control := Pid1Sites.cleanup_control (fun inv sel pc => Overflow.overflow_chain inv sel pc)
    Pid1Sites.launchReturnChain Pid1Sites.launchReturnBranch inv (gateSite_parent_of_ne_launch site (by decide))
    (en.complete 0) (.inr (.inr ⟨_,_,_,found,carry,rfl⟩))
  change _ = 0x400083 ∨ (_,callSites h) ∈ Pid1Sites.cleanupTable at control
  rw [ret] at control
  rcases control with impossible | member
  · contradiction
  · have alternatives : ∀ a ∈ Pid1Sites.cleanupTable, a.1 = 0x4003e8 →
        [0x4008c9] <+: a.2 ∨ [0x400900] <+: a.2 := by decide +kernel
    have here : Here s (Pid1Prov.savedIssueContext en) := .inr ⟨_,_,found,carry,rfl⟩
    rcases alternatives _ member rfl with first | again
    · exact first_open_phase inv src here pc first
    · have phase := (at_calls inv src).reopen _ here pc again
      simp [phase]

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
