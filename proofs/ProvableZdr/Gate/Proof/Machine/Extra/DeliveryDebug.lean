import ProvableZdr.Gate.Proof.Machine.RunTrap
import ProvableZdr.Gate.Proof.Files.DefaultDelivery

/-! CPU debug latches across default signal delivery. The finite scan follows
the accepted cases of KernelFrame.SignalScan. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Files

private theorem kill_debug {s u : KernelState} {pid status es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    Machine.debugPending u = Machine.debugPending s := by
  rw [fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  cases result : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [result] at ran; cases stop <;> contradiction
  | ok r => rw [result] at ran; cases ran; rfl

private theorem finish_debug {s u : KernelState} {es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) :
    Machine.debugPending u = Machine.debugPending s := by
  rw [finish_signal_eq] at ran
  cases intr with
  | none => cases ran; rfl
  | some pair => obtain ⟨_, _⟩ := pair; cases ran; rfl

private theorem finish {s u : KernelState} {tid es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
        s.external.modifyTask tid fun task => {task with sharedSignalWake := false} else s.external}
      es intr = .next u out) : Machine.debugPending u = Machine.debugPending s := by
  have done := finish_debug ran
  exact done

private theorem scan_debug {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external) (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    Machine.debugPending u = Machine.debugPending s := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish ran
    rename_i task isTask
    split at ran <;> try exact finish ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := dequeueSignal s.external t task info
    have next := (dequeue_signal_frame (info := info) ready isTask).2
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :=
      ih next later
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
        exact kill_debug (s := {s with external := k}) ran

/-- Default signal delivery and return-to-user refresh preserve the four CPU debug latches. -/
theorem delivery_debug {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external) (edge : Engine.deliverSignals p s t es intr growth = .next u out) :
    Machine.debugPending u = Machine.debugPending s := by
  have finish (res : Step.Result) (run : Rseq.onUserReturn t res = .next u out)
      (clear : ∀ v events, res = .next v events → Machine.debugPending v = Machine.debugPending s) :
      Machine.debugPending u = Machine.debugPending s := by
    cases res with
    | next v events =>
      simp only [Rseq.onUserReturn] at run
      split at run
      · rename_i stop err; cases stop <;> cases run
      · cases run; exact clear v _ rfl
    | _ => contradiction
  unfold Engine.deliverSignals at edge
  apply finish _ edge
  intro v events body
  split at body
  · split at body
    · exact scan_debug _ ready body
    · exact finish_debug body
  · exact finish_debug body

end ProvableZdr.Gate.Proof.Extra.KernelStop
