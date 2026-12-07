import ProvableZdr.Gate.Proof.Machine.Quiet.RestChildWindow

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov
open Sub.ChildReadEnds Sub.MTruncate Sub.Kept X86 X86Proofs

/-- A completed wait exposes the wait wrapper's RET. The slot invariant excludes
that RET whenever the same child remains outstanding without a failed wait. -/
private theorem no_wait_return {h s w w' d u es tid ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (after : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w')
    (facts : SourceFacts (h ++ [⟨s,d,u,es⟩]) u) (step : Engine.step P s d = .next u es)
    (live : Live (h ++ [⟨s,d,u,es⟩]) tid) (ret : WaitReturned s u ctx) : False := by
  obtain ⟨shown,t,en,found,carried,nr⟩ := ret
  have inactive : ¬Control.selected s := fun sel =>
    scrub_not_carries (Control.activeContext sel.1 sel.2) found carried
  obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step (fun _ _ => inactive)
  rcases frame.visible ctx shown with before | ⟨prior,ent,v,was,kept,rfl⟩
  · exact scrub_not_carries before found carried
  cases Option.some.inj (found.symm.trans was)
  obtain rfl := carries_unique kept carried
  obtain ⟨pc,ip,regs,_⟩ := Sub.Pid1Stack.measured_of_carries src.machine found carried
  have number : (Engine.syscallNumber ent.context).toNat = 61 := by rw [nr]; rfl
  have census : ∀ p ∈ Coverage.syscallRows, p.2 = 61 → p.1 = 0x400270 := by decide
  have addr : pc = (0x400270 : BitVec 64) := BitVec.eq_of_toNat_eq (census _ regs.row number)
  have pos := (slot_of_source (SlotLoose.childSlotStep_of_spill_src Pid1Prov.outputSpill) after facts).ctx tid live _ shown
  have alive := pos.alive
  rw [Census.syscallComplete_rip,ip,addr] at alive
  exact Bool.noConfusion alive

private theorem cleanup_load {h s w tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : Live h tid) (sel : Control.selected s) (pc : s.RIP = 0x40040e) :
    memLoad s.external (s.regValue .rdi + 0x18) 64 ≠ 0 := by
  have mem := mem40040e_of_source (SlotLoose.childSlotStep_of_spill_src Pid1Prov.outputSpill) inv src live sel pc
  rw [RequestPointer.request_at_load inv src sel pc]
  change memLoad s.external 0x451098 64 ≠ 0
  rw [slot_word inv.endpoint.refined.machine sel mem]
  obtain ⟨lo,hi,_⟩ := ChildFds.engine_fork_origin inv live.1
  intro zero
  have eq := congrArg BitVec.toNat zero
  have small : tid.val < 2^64 := by unfold pidMaxLimit at hi; omega
  simp [tidV, Nat.mod_eq_of_lt small] at eq
  omega

/-- The fork/wait region persists until collection or a failed wait. The
process may have exited and lost its task while its parent is still in the region. -/
theorem region_before_failed_wait {h s w tid} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : Live h tid) : ForkWaitState h s := by
  suffices ∀ {g z}, Reached installed g z → ∀ {v tid}, Invariant installed g z v →
      SourceFacts g z → Live g tid → ForkWaitState g z ∧ CleanupTestState z from
    (this inv.reached inv src live).1
  intro g z reach
  induction reach with
  | boot => intro _ _ _ _ live; cases live.1
  | @snoc pre state d u es _ step ih =>
    intro v tid after facts next
    let e : Edge := ⟨state,d,u,es⟩
    obtain ⟨w0,archive⟩ := after.prefix pre.length e (by simp [e])
    have prior : Invariant installed pre state w0 := by simpa [e] using archive
    have src0 := SourceFacts.last (e := e) facts
    rcases live_snoc next with old | ⟨c,n,call,who,nr,_⟩
    · obtain ⟨region,tested⟩ := ih prior src0 old
      refine ⟨?_,cleanupTest_advance prior src0 facts step (cleanup_load prior src0 old) tested⟩
      intro ctx here
      rcases forkWait_step prior src0 region step here with pos | ⟨pc,exit_,own | returned⟩
      · exact pos
      · obtain ⟨i,rfl,sel,rfl,sel',notRet⟩ := own
        obtain rfl := here_selected sel' here
        change (state.RIP.toNat,u.RIP.toNat) ∈ forkWaitExits at exit_
        have window := after.endpoint.refined.lifetime.parent tid next.1 sel'.1 sel'.2
        simp only [forkWaitExits,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at exit_
        rcases exit_ with ⟨_,dst⟩ | ⟨_,dst⟩ | ⟨from_,dst⟩ | ⟨_,dst⟩
        · rw [dst] at window; exact ((by decide : ¬ChildWindow 0x403a61) window).elim
        · rw [dst] at window; exact ((by decide : ¬ChildWindow 0x404444) window).elim
        · exact (cleanup_jump prior tested sel from_ step dst).elim
        · exact (notRet dst).elim
      · exact (no_wait_return prior src0 after facts step next returned).elim
    · refine ⟨forkWait_born prior src0 after facts step call who nr,?_⟩
      obtain ⟨sel,pc⟩ := fork_return_position prior src0 step call who nr
      intro ctx shown
      obtain rfl := here_selected sel (.inl shown)
      exact ⟨fun eq => by change u.RIP = _ at eq; rw [eq] at pc; contradiction,
        fun eq => by change u.RIP = _ at eq; rw [eq] at pc; contradiction⟩

theorem window_before_failed_wait {h s w tid i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (live : Live h tid) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (after : Control.selected u) : ChildWindow u.RIP.toNat :=
  window_run_of_region inv src live (region_before_failed_wait inv src live) sel step after

end ProvableZdr.Gate.Proof.QuietRest
