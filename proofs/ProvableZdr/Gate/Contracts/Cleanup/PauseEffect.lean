import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Contracts.Cleanup.PauseCuts
import ProvableZdr.Gate.Contracts.Cleanup.PauseMachine

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- A blocking pause appends an observed parent syscall and changes PID 1's
task record. Each existing child attempt retains its own kernel observations. -/
theorem pid1_pause_attempts {h s w u} (inv : Invariant installed h s w)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (step : Engine.step P s (.reply []) = .next u []) :
    AttemptRefinement installed (history (h ++ [⟨s,.reply [],u,[]⟩])) := by
  obtain ⟨v,t,accepted,off,after,blocked,_,_,_,frame⟩ :=
    pid1_pause_reply_frame inv.endpoint.pid1Quiet pending nr (inv.endpoint.pid1Process.seccomp c) []
  cases (Step.Result.next.inj (accepted.symm.trans step)).1
  let e := Edge.mk s (.reply []) u []
  have call : e.call = some ⟨pid1,34,Engine.syscallArguments c.entry.context,none⟩ := by
    simp [e,Edge.call,c.selected,pending,after,blocked,nr,bind,pure,Option.bind]
  have number (obs : Call) (hc : e.call = some obs) : obs.nr = 34 := by
    cases Option.some.inj (call.symm.trans hc); rfl
  have log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    change u.external.drivers.nsmRequests = s.external.drivers.nsmRequests; rw [frame.kernel]
  have same := blocking_pause_observation (a := monAt installed h) rfl (nsm_silent log) call
  have diff (tid : Tid) (more : 1 < tid.val) : pid1 ≠ tid := by rintro rfl; contradiction
  apply Successor.attempts_quiet_syscall (e := e) inv.endpoint.refined.attempts rfl
  · change (monAt installed (h ++ [e])).attempts = _
    have snoc : (monAt installed (h ++ [e])).attempts = (observe installed (monAt installed h) e).attempts := by
      simp [monAt,monitor,List.foldl_append]
    rw [snoc]
    rcases same with kept | kept <;> rw [kept]
  · intro obs hc _; rw [number obs hc]; decide
  · intro obs hc _; rw [number obs hc]; decide
  · apply Successor.sinkRead_none_of_nr
    intro obs hc _; rw [number obs hc]; decide
  · intro tid more; simp [executed,e,c.selected,diff tid more,Id.run,pure]
  · intro tid more; simp [childSelected,e,c.selected,diff tid more]
  · rfl
  · intro tid more; exact frame.peer tid (Ne.symm (diff tid more))
  · intro tid _
    change u.external.process? tid.toProcessId = s.external.process? tid.toProcessId
    rw [frame.kernel]; rfl

/-- The blocked pause effect holds exactly when inode 7 is absent or the
frozen observer has recorded truncation and reached the paused phase. -/
theorem pid1_pause_effect_iff {h s w u} (inv : Invariant installed h s w)
    (site : siteAt h s = .cleanup)
    {c : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some c)
    (nr : Engine.syscallNumber c.entry.context = 34) (step : Engine.step P s (.reply []) = .next u []) :
    let e := Edge.mk s (.reply []) u []
    Effect installed h w e w ↔ s.external.fileSystem.contents.get? 7 = none ∨
      ((monAt installed h).truncateAttempted = true ∧ (monAt installed h).session.phase = .paused) := by
  intro e
  obtain ⟨v,accepted,edge,trace,valid⟩ := pid1_pause_trace inv pending nr
  cases (Step.Result.next.inj (accepted.symm.trans step)).1
  constructor
  · intro effect; exact valid.mp effect.endpoint.monitor
  intro ready
  obtain ⟨v,accepted,mem,kill,late,wire,life⟩ := pid1_pause_cuts inv site pending nr
  cases (Step.Result.next.inj (accepted.symm.trans step)).1
  obtain ⟨v,accepted,machine⟩ := pid1_pause_machine inv pending nr
  cases (Step.Result.next.inj (accepted.symm.trans step)).1
  obtain ⟨v,_,accepted,_,_,call,_,quiet,parent,noKvm,_⟩ := pid1_pause_edge inv pending nr
  cases (Step.Result.next.inj (accepted.symm.trans step)).1
  refine ⟨edge,⟨mem,trace.tail,trace.channels,valid.mpr ready,trace.bytes,trace.nsm,
    edge.after,late,⟨fun _ => wire,pid1_pause_attempts inv pending nr step,machine,kill,life⟩,quiet,parent,noKvm⟩,trace.sources.extend,?_,?_,
    inv.index_of_keep trace.plan (.noSent trace.plan (.of_nonwrite call (by decide : (34 : Nat) ≠ 1)))⟩
  · intro _
    refine ⟨?_,?_,fun _ _ => by simp [e]⟩
    · intro obs hc; cases Option.some.inj (call.symm.trans hc)
      exact (by decide : (34 : Nat) ≠ 57)
    · intro obs hc _ opened; cases Option.some.inj (call.symm.trans hc)
      exact ((by decide : (34 : Nat) ≠ 2) opened).elim
  · rw [trace.plan]; exact .keep rfl rfl

end ProvableZdr.Gate.Proof.Cleanup
