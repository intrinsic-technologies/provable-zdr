import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Network
import ProvableZdr.Gate.Proof.NetworkPeer
import ProvableZdr.Gate.TraceProofs.StartupReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection

/-- The accepted packets for a quiet startup call are exactly the empty packet
both before and after network activity. Replay that packet from the old joint
source to keep its existing standalone prefix. -/
theorem networkAtStartup {h j w id event u log tid task entry}
    (inv : Invariant installed h j w) (mi : MachineInv j) (held : EngineReplay h j)
    (child : outstandingChild h = some tid) (selected : j.external.current = some tid)
    (row : j.external.task? tid = some task) (phase : task.phase = .syscall entry)
    (quiet : task.signalPending = false) (call : StartupCall entry)
    (step : Engine.step P j (.network id event) = .next u log) :
    EngineReplay (h ++ [⟨j,.network id event,u,log⟩]) u := by
  have tables := (network_child_tables step).1
  have view := network_view step
  have afterRow : u.external.task? tid = some task := by simpa only [KernelData.task?,tables] using row
  have afterSelected := (current_of_socket_view view).trans selected
  obtain ⟨_,procs⟩ := mi.procs
  have before : StartupCall.Pending j tid task entry :=
    ⟨selected,row,phase,mi.seccomp _ _ row,quiet,mi.childCalls.refresh procs.tasks row,mi.pid1.noKvm⟩
  have after : StartupCall.Pending u tid task entry :=
    ⟨afterSelected,afterRow,phase,before.filters,quiet,before.refresh,network_noKvm before.kvm view⟩
  apply networkStepOfSources mi held step (fun record => recordedChild inv record)
  · intro i q run joint past solo t saved rec current source found ph caller ans v events reply
    have same := Option.some.inj (current.2.1.symm.trans child)
    subst tid
    have hi := Nat.le_of_lt ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).2.1
    rw [call.step after hi] at reply
    split at reply
    · rename_i empty
      obtain ⟨old,_,_,_⟩ := pendingSyscall?_of selected row phase
      apply source.reply old ans
      simpa only [ite_eq_left empty] using call.step before hi ans
    · contradiction
  · intro i q run joint past solo t work _ current _ found ph
    have same := Option.some.inj (current.2.1.symm.trans child)
    rw [same,row] at found
    cases Option.some.inj found
    rw [phase] at ph
    contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay
