import ProvableZdr.Gate.Proof.ReplyCut

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUserProofs Spec Spec.Gate

/-- Send and ioctl cannot introduce a child or reap one. The live return PCs
are inside the permitted child window. A parked return imposes no live-PC
obligation and its task is neither a pending nor a blocked kill. -/
theorem wrapper_return_process_cuts {h : List Edge} {e : Edge} {c pc value}
    (life : ChildLifetime h e.before)
    (cut : ReturningCut e.after pc value) (site : pc = 0x4000f8 ∨ pc = 0x400170)
    (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1 ∨ c.nr = 16)
    (tasks : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks)
    (groups : ∀ p, p ∈ e.after.external.processes → p ∈ e.before.external.processes) :
    KillCut installed (h ++ [e]) e.after ∧ ChildLifetime (h ++ [e]) e.after := by
  have keep : childAfter (outstandingChild h) e = outstandingChild h := by
    rcases nr with w | i <;> simp [childAfter, call, pid, *]
  have parent : ChildWindow pc.toNat := by rcases site with rfl | rfl <;> decide +kernel
  cases cut with
  | live user rip _ =>
    refine ⟨Successor.kill_away user ?_ ?_, life.advance keep tasks groups (fun _ _ _ _ => rip ▸ parent)⟩
    all_goals rw [rip]; rcases site with rfl | rfl <;> decide +kernel
  | parked away found phase _ _ =>
    refine ⟨⟨fun user => (away user.1).elim, fun user => (away user.1).elim, ?_⟩,
      life.advance keep tasks groups (fun _ _ cur => (away cur).elim)⟩
    intro task entry lookup state
    obtain rfl := Option.some.inj (found.symm.trans lookup)
    rcases state with pending | ⟨reason,blocked⟩ <;> simp_all

end ProvableZdr.Gate.Proof
