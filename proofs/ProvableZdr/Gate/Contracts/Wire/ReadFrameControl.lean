import ProvableZdr.Gate.Proof.ReplyCut

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs

/-- The scheduler either parks a pending reader or returns through the
measured read RET, which can itself remain parked. -/
inductive ReadControl (s : KernelState) : Prop where
  | returned {value} (cut : ReturningCut s 0x4000d0 value)
  | blocked {task entry wait} (away : s.external.current ≠ some pid1)
      (found : s.external.task? pid1 = some task) (park : task.phase = .blocked entry wait)
      (read : (Engine.syscallNumber entry.context).toNat = 0)

theorem ReadControl.cuts {h w} {e : Edge} {c} (inv : Invariant installed h e.before w)
    (control : ReadControl e.after) (call : e.call = some c) (pid : c.tid = pid1) (read : c.nr = 0)
    (tasks : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks)
    (groups : ∀ g, g ∈ e.after.external.processes → g ∈ e.before.external.processes)
    (pending : SendPendingCut installed (h ++ [e]))
    (low : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte e.after a = none) :
    MachineCuts installed (h ++ [e]) e.after w ∧ KillCut installed (h ++ [e]) e.after ∧
      ChildLifetime (h ++ [e]) e.after := by
  have keep : childAfter (outstandingChild h) e = outstandingChild h := by simp [childAfter,call,pid,read]
  have life := inv.endpoint.refined.lifetime
  cases control with
  | returned cut =>
    refine ⟨returning_machine_cuts cut (by decide +kernel) pending low,?_⟩
    cases cut with
    | live user pc _ =>
      refine ⟨Successor.kill_away user ?_ ?_,life.advance keep tasks groups (fun _ _ _ _ =>
        pc ▸ (by decide +kernel : ChildWindow (0x4000d0 : BitVec 64).toNat))⟩
      all_goals rw [pc]; decide +kernel
    | parked away found parked _ _ =>
      refine ⟨⟨fun user => (away user.1).elim,fun user => (away user.1).elim,?_⟩,
        life.advance keep tasks groups (fun _ _ selected => (away selected).elim)⟩
      intro task entry lookup state
      obtain rfl := Option.some.inj (found.symm.trans lookup)
      rcases state with sys | ⟨reason,blocked⟩ <;> simp_all
  | blocked away found blocked number =>
    refine ⟨⟨fun record => (away record.1).elim,fun cur => (away cur).elim,fun cur => (away cur).elim,
        fun cur => (away cur).elim,?_,fun cur => (away cur.1).elim,pending,low⟩,
      ⟨fun user => (away user.1).elim,fun user => (away user.1).elim,?_⟩,
      life.advance keep tasks groups (fun _ _ cur => (away cur).elim)⟩
    · rintro (⟨ctx,context,_⟩ | ⟨task,entry,other,phase,_⟩)
      · simp [Control.scrubContext,found,blocked] at context
      · obtain rfl := Option.some.inj (found.symm.trans other)
        simp [blocked,Task.Phase.syscallEntry?] at phase
    · intro task entry other phase kill
      obtain rfl := Option.some.inj (found.symm.trans other)
      rcases phase with sys | ⟨wait,ph⟩
      · rw [blocked] at sys; contradiction
      · rw [blocked] at ph
        cases ph
        omega

end ProvableZdr.Gate.Contracts.Wire
