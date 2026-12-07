import ProvableZdr.Gate.Proof.Sub.EmitCuts.HandlerCases
import ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupWire
import ProvableZdr.Gate.Proof.Sub.EmitCuts.C2Attempt
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostForkCalls
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- All seven successor fields for the last-writer close follow from its classified edge. -/
theorem closeEffect {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (emit : Emitting h s d) (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c)
    (nr : c.nr = 3) (closed : Cleanup.InputClose h ⟨s,d,u,es⟩) : CleanupEffect h s d u es c := by
  have reply : ∃ a, d = .reply a := by
    rcases issued.packet with ⟨a, eq, _⟩ | ⟨_, _, entry, _, _, found, ph, _, _, _, num, _⟩
    · exact ⟨a, eq⟩
    · have excluded := inv.sourceFacts.extra.stop.pid1_blocked_number found ph
      have n : Engine.syscallNumber entry.context = 3 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
      simp [n] at excluded
  obtain ⟨a, rfl⟩ := reply
  let e : Edge := ⟨s,.reply a,u,es⟩
  have pipe : ∀ f, e.callFile c = some f → ∃ id, f.target = .pipe id := by
    intro f atFile
    obtain ⟨_,_,_,_,_,seen,file,target,_⟩ := closed
    cases Option.some.inj (issued.observed.symm.trans seen)
    cases Option.some.inj (file.symm.trans atFile)
    exact ⟨_,target⟩
  have storage := HandlerWalks.close_storage inv mi step issued.observed issued.parent nr pipe
  have peers := (HandlerWalks.close_properties inv mi step issued.observed issued.parent nr
    (by intro _ _ eq; cases eq) pipe).1
  have frame : Cleanup.C2.InputCloseFrame e := by
    refine ⟨peers.events, fun tid other => peers.tasks tid ?_, fun tid other => peers.groups _ ?_⟩
    · intro eq
      subst tid
      exact (by decide : ¬ 1 < pid1.val) other
    · intro eq
      have val := congrArg ProcessId.val eq
      change tid.val = 1 at val
      omega
  obtain ⟨_,_,_,_,_,monitor⟩ := closed.monitor
  have after := cleanupAfter (currentKernelPc inv)
    inv mi step issued.observed issued.parent (by simp [nr,cleanupNumbers])
  obtain ⟨tasks, groups⟩ := peers.domains inv.endpoint.pid1Process
  refine ⟨?_, Cleanup.C2.attempts_step_of_inputClose_frame inv mi (machineInv_step inv mi step)
    site step emit closed frame, storage.images, storage.backing, storage.privateWrites,
    inv.endpoint.refined.lifetime.advance ?_ tasks groups ?_, Cleanup.C1.killReturned inv step issued⟩
  · unfold SendPendingCut
    rw [monitor]
    exact inv.endpoint.memory.sendPending
  · simp [childAfter, issued.observed, issued.parent, nr]
  · intro _ _ cur user
    have ret := after.live ⟨cur,user⟩
    simp only [cleanupRets,List.mem_cons,List.not_mem_nil,or_false] at ret
    rcases ret with pc|pc|pc|pc|pc|pc|pc|pc <;> rw [pc] <;> decide

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
