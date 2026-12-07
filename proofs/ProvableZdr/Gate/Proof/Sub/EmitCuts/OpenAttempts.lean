import ProvableZdr.Gate.Proof.Sub.EmitCuts.Pending

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs Cleanup

/-- A truncating open can change the session and file contents. It leaves the attempt
rows and the child task/process tables intact and emits no child event. -/
theorem openAttempts {h s w u es c a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) (seen : (Edge.mk s (.reply a) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2) (ptr : c.args.arg1 = 0x4070ef) (flags : c.args.arg2 = 0x80201)
    (mode : (Syscalls.Files.Open.Arguments.decode c.args).toRequest.mode = 0)
    (retry : (monAt installed h).session.phase ≠ .retryTruncate) (paused : (monAt installed h).session.phase ≠ .paused) :
    AttemptRefinement installed (history (h ++ [⟨s,.reply a,u,es⟩])) := by
  let e : Edge := ⟨s,.reply a,u,es⟩
  have request := truncate_arguments ptr flags mode
  obtain ⟨_,_,empty,_⟩ := truncate_reply_observed inv step seen pid nr request
  have attempts : (monAt installed (h ++ [e])).attempts = (monAt installed h).attempts := by
    rcases truncate_reply_observation inv step seen pid nr ptr flags request
      (fun _ _ _ => mi.file7.metadataContents) with obs | obs
    · exact (truncate_monitor_projection retry paused obs (.inl rfl)).2.2.1
    · exact (truncate_monitor_projection retry paused obs (.inr rfl)).2.2.1
  obtain ⟨r,ran,finished⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step seen pid
  rw [nr] at ran
  obtain ⟨tasks,_,_,groups,v,out⟩ := Files.open_dispatch_process_tables ran
  have old {t} (found : r.kernel.task? pid1 = some t) : s.external.task? pid1 = some t := by
    simpa only [KernelData.task?,tasks] using found
  obtain ⟨caller,post⟩ := Contracts.Attempt.complete_returns out
    (fun t found => ⟨inv.endpoint.pid1Quiet.not_pending (old found),(mi.pid1.settled t (old found)).notify⟩) finished
  have cur : s.external.current = some pid1 := (Files.actor_of_call seen).trans (congrArg some pid)
  have other (tid : Tid) (lt : 1 < tid.val) : pid1 ≠ tid := by
    rintro rfl
    exact (by decide : ¬ 1 < pid1.val) lt
  have numbered (k : Nat) (apart : 2 ≠ k) : ∀ q, e.call = some q → q.tid = pid1 → q.nr ≠ k := by
    intro q call _
    cases Option.some.inj (seen.symm.trans call)
    rwa [nr]
  refine C2.attempts_step_of_quiet_syscall inv attempts (numbered _ (by decide)) (numbered _ (by decide))
    (Successor.sinkRead_none_of_nr (numbered _ (by decide))) ?_ ?_ empty ?_ ?_
  · intro tid lt
    simp [executed,cur,other tid lt]
  · intro tid lt
    simp [childSelected,cur,other tid lt]
  · intro tid lt
    rw [post]
    change (r.kernel.setTask pid1 {caller.task with phase := .user}).task? tid = _
    rw [LinuxUserProofs.task?_setTask,ite_eq_right (other tid lt)]
    simp only [KernelData.task?,tasks]
  · intro tid _
    rw [post]
    change r.kernel.process? _ = s.external.process? _
    simp only [KernelData.process?, groups]

theorem attemptsOfCut {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (issued : IssuedCall h ⟨s,d,u,es⟩ c)
    (cut : EmissionCut h ⟨s,d,u,es⟩)
    (child : c.nr ∈ [61,62] → AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩]))) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  cases cut with
  | child returned =>
    apply child
    cases returned with
    | kill seen _ _ | waitError seen _ _ _ _ _ _ | collected seen _ _ _ _ _ _ _ _ =>
      cases Option.some.inj (issued.observed.symm.trans seen)
      simp
  | openModel seen pid nr ptr flags mode retry paused _ =>
    exact openAttempts inv mi step seen pid nr ptr flags mode retry paused
  | retry packet phase remaining _ =>
    exact (retryEffect inv mi step issued packet phase remaining).attempts

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
