import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.ForkIssueCut
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.RetWalk
import ProvableZdr.Gate.Census.Rows.F400200

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census
open Pid1OpenSites.Launch

/-- After the MOV loading SYS_fork, the parent's next instruction issues fork.
Scheduling other tasks cannot advance the parent's visible context. -/
theorem noLaterForkLoad {h s w pre x tail task entry} (inv : Invariant installed h s w)
    (cut : h = pre ++ x :: tail) (quiet : NoForkResult tail)
    (found : s.external.task? pid1 = some task) (saved : Saved task.phase entry)
    (read : (Engine.syscallNumber entry.context).toNat = 0)
    {i} (dec : x.decision = .run i) (sel : Control.selected x.before) (ip : x.before.RIP = 0x40020f) : False := by
  obtain ⟨_,_,before,_⟩ := cutInv inv cut
  obtain ⟨step,path⟩ := last_segment (e := x) (cut ▸ inv.reached)
  obtain ⟨row,_,next⟩ := F400200.step40020f before sel ip (dec ▸ step)
  have after : Control.selected x.after := ⟨row.current.trans sel.1,row.task ▸ sel.2⟩
  have visible : Control.scrubContext (tail.head?.elim s Edge.before) = some (ThreadContext.capture x.after) := by
    apply PhaseWindows.shown_next _ after
    cases path with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons => exact .inr ⟨_,_,rfl,rfl⟩
  rcases PhaseWindows.next_own_of (fun prior => prior.machineInv) inv tail (pre ++ [x]) (by simpa using cut) visible
    with ⟨shown,_⟩ | ⟨l,y,r,split,shown,own,_⟩
  · rcases saved with ph | ⟨_,ph⟩ <;> simp [Control.scrubContext,found,ph] at shown
  · obtain ⟨j,runs,on⟩ := PhaseWindows.own_selected own
    have ctxEq := Option.some.inj (shown.symm.trans (Control.activeContext on.1 on.2))
    have issuePC : y.before.RIP = 0x400214 := by
      change (ThreadContext.capture y.before).RIP = _
      rw [←ctxEq]
      exact next.1
    apply noLaterForkIssue inv (pre := (pre ++ x :: l)) (x := y) (tail := r)
      (by simpa [split,List.append_assoc] using cut) _ found saved read runs on issuePC
    exact fun z mem => quiet z (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem))

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
