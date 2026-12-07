import ProvableZdr.Gate.Proof.Sub.KfFields.RetryPending
import ProvableZdr.Gate.Proof.Sub.KfFields.PassiveCalls
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryHeldFiles

namespace ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame Extra.KernelStop

/-- The source write supplies an open file. A retry preserves that file while
the resulting parent wait references it, whether the actor was PID 1 or its child. -/
theorem calls_resume {s u tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Pid1CallFds u := by
  apply resume_of_live_phase mi step (fork_statuses mi step)
    (fun parent => by subst tid; exact fun _ _ hit => parent_retry_no_pending mi step hit)
  intro t e w fd found blocked nr head
  have frame := KernelFrame.resume mi step
  have source : ∃ old, Coverage.WaitingAt s.external pid1 e old ∧ old.references.head? = some fd := by
    by_cases same : tid = pid1
    · subst tid
      obtain ⟨_,_,actor,saved,old,_,_,prior,ph,hist,_,_⟩ := frame.trace
      obtain rfl := (hist.self t found).2.2.1 e (.inl ⟨w,blocked⟩)
      exact ⟨old,⟨actor,prior,ph⟩,(pid1_retry_references mi prior ph step found blocked).1.trans head⟩
    · obtain ⟨old,was,chg⟩ := frame.passive.waits _ _ _ (Ne.symm same) ⟨t,found,blocked⟩
      refine ⟨old,was,?_⟩
      cases chg <;> exact head
  obtain ⟨old,⟨b,row,prior⟩,ref⟩ := source
  obtain ⟨_,_,view,_⟩ := mi.fds.writeBlocked ⟨b,old,fd,row,prior,nr,ref⟩
  cases Option.some.inj (ref.symm.trans (view.blocked b old row prior))
  obtain ⟨_,opened,_⟩ := view.opened
  exact RetryHeldFiles.present_of_blocked mi step (Option.isSome_of_eq_some opened) found blocked (List.mem_of_mem_head? head)

end ProvableZdr.Gate.Proof.Sub.KfFields.CallDescriptors
