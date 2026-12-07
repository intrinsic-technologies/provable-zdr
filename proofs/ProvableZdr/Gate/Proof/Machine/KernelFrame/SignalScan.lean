import ProvableZdr.Gate.Proof.Files.SignalDequeue
import ProvableZdr.Gate.Proof.Files.Return

namespace ProvableZdr.Gate.Proof.Files
expose_eqn LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery as finish_signal_eq
end ProvableZdr.Gate.Proof.Files

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Files

/-- Kernel mutations during a default signal scan, before the rseq refresh. -/
inductive Scan : KernelData → KernelData → Prop where
  | refl (k) : Scan k k
  | clearWake (k : KernelData) (tid : Tid) :
      Scan k (k.modifyTask tid fun t => {t with sharedSignalWake := false})
  | dequeue {k : KernelData} {id t} (safe : DeliveryReady k) (row : k.task? id = some t) (info : Signal.Info) :
      Scan k (dequeueSignal k id t info)
  | fatal {s u : KernelState} {pid status es out} (ready : DeliveryReady s.external)
      (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
      Scan s.external u.external
  | trans {k m u} : Scan k m → Scan m u → Scan k u

theorem finish_external {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted = .next u out) :
    u.external = s.external := by
  rw [finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; rfl
  | some v => obtain ⟨_,_⟩ := v; cases ran; rfl

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : Scan s.external u.external := by
  split at ran <;> rw [finish_external ran]
  · exact .clearWake _ _
  · exact .refl _

/-- An accepted pending-signal delivery pass returns, drops a signal,
or calls the fatal exit path. Dequeuing the signal preserves the root
namespace, the init task's group and the installed signal dispositions. -/
theorem signalScan {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : Scan s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i task isTask
    split at ran <;> try exact finish_wake ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := dequeueSignal s.external t task info
    have next := (dequeue_signal_frame (info := info) ready isTask).2
    have prior := Scan.dequeue ready isTask info
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :=
      prior.trans (ih next later)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [isDefault,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.trans (.fatal (s := {s with external := k}) next ran)

/-- A delivery ends with one refresh of the selected task after the finite signal scan. -/
theorem delivery_end {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    ∃ v events, Scan s.external v.external ∧ Rseq.onUserReturn t (.next v events) = .next u out := by
  unfold Engine.deliverSignals at ran
  have finish (res : Step.Result) (run : Rseq.onUserReturn t res = .next u out)
      (pre : ∀ v events, res = .next v events → Scan s.external v.external) :
      ∃ v events, Scan s.external v.external ∧ Rseq.onUserReturn t (.next v events) = .next u out := by
    cases res with
    | next v events => exact ⟨v, events, pre v events rfl, run⟩
    | _ => cases run
  apply finish _ ran
  intro v events body
  split at body
  · split at body
    · exact signalScan _ ready body
    · rw [finish_external body]; exact .refl _
  · rw [finish_external body]; exact .refl _

end ProvableZdr.Gate.Proof.KernelFrame
