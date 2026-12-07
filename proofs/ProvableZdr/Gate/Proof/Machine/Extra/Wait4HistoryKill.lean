import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryMemory
import ProvableZdr.Gate.Proof.Machine.ProcessKill

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.SignalKill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private theorem wake {k : KernelData} (p tid sig) (old : DefaultChildSignal k) :
    DefaultChildSignal (k.wakeForSignal p tid sig).1 := by
  unfold KernelData.wakeForSignal
  dsimp only [Id.run,pure,bind]
  repeat' split
  all_goals first | exact old.of_processes rfl |
    exact (old.update p (fun group => {group with signalTarget := some _}) (fun _ => rfl)).of_processes rfl

private theorem effect {k u pid tid} (old : DefaultChildSignal k) (changed : Contracts.Sink.ChildKillEffect k pid tid u) :
    DefaultChildSignal u := by
  cases changed with
  | unchanged => exact old
  | queued q _ => exact (wake _ _ _ old).update _ _ (fun _ => rfl)
  | committed q => exact ((wake _ _ _ old).update pid (fun p => {p with sharedPending := q}) (fun _ => rfl)).update _ _ (fun _ => rfl)

theorem dispatch {h s w t answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external t) (nr : Engine.syscallNumber call.entry.context = 62)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  have init : t = pid1 := by
    apply Classical.byContradiction
    intro child
    have listed := mi.childCalls.pending_number child call
    rw [nr] at listed
    exact absurd listed (by decide)
  subst t
  rw [nr] at ran
  apply Rows.dispatch (handler := Kill.execute) rfl _ ran
  intro last out body
  obtain ⟨_,_,changed⟩ := Procs.KillCall.handlerEffect inv call nr body
  exact ⟨fun off => (off call.selected).elim,fun old => effect old changed⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.SignalKill
