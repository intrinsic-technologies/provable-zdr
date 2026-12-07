import ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
import ProvableZdr.Gate.Proof.Machine.ChildKept
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem TaskBound.preserve {h e} (old : TaskBound h e.before)
    (unchanged : childAfter (outstandingChild h) e = outstandingChild h)
    (back : ∀ t task, e.after.external.task? t = some task → ∃ prev, e.before.external.task? t = some prev) :
    TaskBound (h ++ [e]) e.after := by
  intro tid task other hit
  obtain ⟨prev,found⟩ := back tid task hit
  exact (outstandingChild_snoc h e).trans (unchanged.trans (old tid prev other found))

theorem TaskBound.run {h s u es i} (old : TaskBound h s) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : TaskBound (h ++ [⟨s,.run i,u,es⟩]) u := by
  apply old.preserve (e := ⟨s,.run i,u,es⟩) rfl
  intro tid now hit
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process mi.defaultActions step with
    keep | ⟨actor,mid,caller,entry,_,keep,called,target⟩
  · exact (keep.tasks tid now hit).imp fun _ h => h.1
  · change u.external.task? tid = some now at hit
    rw [target,task?_setTask] at hit
    split at hit
    · rename_i eq
      subst tid
      exact (keep.tasks _ _ called).imp fun _ h => h.1
    · exact (keep.tasks tid now hit).imp fun _ h => h.1

theorem TaskBound.schedule {h s u es next} (old : TaskBound h s) (mi : MachineInv s)
    (step : Engine.step P s (.schedule next) = .next u es) : TaskBound (h ++ [⟨s,.schedule next,u,es⟩]) u := by
  apply old.preserve (e := ⟨s,.schedule next,u,es⟩) rfl
  intro t task found
  have keep := ChildKept.schedule (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step
  exact (keep.tasks t task found).imp fun _ h => h.1

theorem TaskBound.network {h s u es id event} (old : TaskBound h s)
    (step : Engine.step P s (.network id event) = .next u es) : TaskBound (h ++ [⟨s,.network id event,u,es⟩]) u := by
  apply old.preserve (e := ⟨s,.network id event,u,es⟩) rfl
  intro t task found
  exact ⟨task,by simpa only [KernelData.task?,(network_child_tables step).1] using found⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
