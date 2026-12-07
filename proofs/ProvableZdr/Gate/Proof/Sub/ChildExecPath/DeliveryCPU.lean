import ProvableZdr.Gate.Proof.Machine.Extra.DeliveryDebug

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs Files

abbrev Interrupt := Option (BitVec 64 × Syscalls.Errno)

/-- A default handler can begin exit without restoring a return, or finish
delivery and rewind an interrupted SYSCALL. All other processor fields come
from the state supplied to delivery. -/
def DeliveryCPU (s u : KernelState) (intr : Interrupt) : Prop :=
  u = {s with external := u.external} ∨ ∃ number code, intr = some (number,code) ∧
    u = {Engine.settleInterrupted s number code none with external := u.external}

theorem fatal_cpu {s u : KernelState} {pid status es out}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es false = .next u out) :
    u = {s with external := u.external} := by
  rw [fatal_delivery_eq] at ran
  change (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at ran
  cases result : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [result] at ran; cases stop <;> contradiction
  | ok r => rw [result] at ran; cases ran; rfl

private theorem finish_cpu {s u : KernelState} {es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) :
    DeliveryCPU s u intr := by
  rw [finish_signal_eq] at ran
  cases intr with
  | none => cases ran; exact .inl rfl
  | some pair => obtain ⟨n,c⟩ := pair; cases ran; exact .inr ⟨n,c,rfl,rfl⟩

private theorem finish_wake {s u : KernelState} {tid es out intr}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
        s.external.modifyTask tid fun task => {task with sharedSignalWake := false} else s.external}
      es intr = .next u out) : DeliveryCPU s u intr := by
  have witness := finish_cpu ran
  exact witness

private theorem scan_cpu {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external) (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    DeliveryCPU s u intr := by
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish_wake ran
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
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth = .next u out) :
        DeliveryCPU s u intr := ih (s := {s with external := k}) next later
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
        exact .inl (fatal_cpu (s := {s with external := k}) ran)

theorem delivery_cpu {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external) (edge : Engine.deliverSignals p s t es intr growth = .next u out) :
    DeliveryCPU s u intr := by
  have finish (res : Step.Result) (run : Rseq.onUserReturn t res = .next u out)
      (before : ∀ v events, res = .next v events → DeliveryCPU s v intr) : DeliveryCPU s u intr := by
    cases res with
    | next v events =>
      have eq : u = {v with external := u.external} := by
        simp only [Rseq.onUserReturn] at run
        split at run
        · rename_i stop _; cases stop <;> cases run
        · cases run; rfl
      rcases before v events rfl with same | ⟨n,c,tag,same⟩
      · exact .inl (eq.trans (congrArg (fun x : KernelState => {x with external := u.external}) same))
      · exact .inr ⟨n,c,tag,eq.trans (congrArg (fun x : KernelState => {x with external := u.external}) same)⟩
    | _ => contradiction
  unfold Engine.deliverSignals at edge
  apply finish _ edge
  intro v events body
  split at body
  · split at body <;> first | exact scan_cpu _ ready body | exact finish_cpu body
  · exact finish_cpu body

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
