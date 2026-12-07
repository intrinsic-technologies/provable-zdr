import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Resume

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts

/-- An accepted resume executes on the original kernel when its first native attempt
cannot ask the stack-growth driver to retry. The final driver sweep is idle without KVM. -/
theorem resume_first_attempt {k : KernelData} {answers cpu r}
    (safe : ∀ id st n rem, (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run
      ⟨k,answers,[],some [],cpu⟩ ≠ .error (.input (.grewStack id st n rem)))
    (run : Syscalls.run k answers (Syscalls.resume pid1) cpu = .ok r) :
    ∃ mid v, (resumeStep pid1).run ⟨k,answers,[],some [],cpu⟩ = .ok (v,mid) ∧
      (VM.NoKvm mid.kernel → r.kernel = mid.kernel) := by
  unfold Syscalls.run runOutcome at run
  simp only [StateT.run_map] at run
  cases done_ : (Syscalls.resume pid1).run ⟨k,answers,[],none,cpu⟩ with
  | error stop => simp [done_,Bind.bind,Except.bind,Functor.map,Except.map] at run
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    simp only [done_,Bind.bind,Except.bind,Functor.map,Except.map] at run
    split at run <;> try contradiction
    cases run
    obtain ⟨finished,wrapped,kernel⟩ := first_run_of_no_growth (c := ⟨k,answers,[],none,cpu⟩) safe done_
    rw [kernel]
    unfold withDriverReleaseOnCompletion at wrapped
    have tail := Transfers.run_get_bind wrapped
    dsimp only at tail
    split at tail
    rotate_left
    · contradiction
    obtain ⟨value,mid,actual,tail⟩ := Attempt.run_bind_ok tail
    have tail := Transfers.run_get_bind tail
    refine ⟨mid,value,actual,?_⟩
    split at tail
    · obtain ⟨⟨⟩,next,sweep,ret⟩ := Attempt.run_bind_ok tail
      cases ret
      intro clean
      have skip (space) : (Driver.releaseUnheld space).run mid = .ok ((),mid) :=
        VM.releaseUnheld_run_of_allKvmReferenced space mid clean.allKvmReferenced
      rw [skip] at sweep
      cases sweep
      rfl
    · cases tail; exact fun _ => rfl

theorem resume_home {h s w u es a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume pid1 a) = .next u es) :
    ∀ t, u.external.task? pid1 = some t → t.space = ⟨0⟩ := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨_,_,task,_,_,_,_,found,_,changed,_⟩ := Resume.resume_trace_full
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.sockets
    (fun t e w => facts.waits pid1 t e w) ran
  exact fun t row => (changed.self t row).1.trans (inv.endpoint.refined.machine.images.taskSpace task found)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
