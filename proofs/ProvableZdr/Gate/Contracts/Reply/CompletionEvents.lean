import ProvableZdr.Gate.Proof.Files.DefaultDelivery
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem finishEvents {s u : KernelState} {es out intr}
    (run : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es intr = .next u out) : out = es := by
  rw [Proof.Files.finish_signal_eq] at run
  cases intr <;> cases run <;> rfl

private theorem signalEvents {s u : KernelState} (fuel : Nat) {es out intr growth}
    (ready : Proof.Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo P fuel s pid1 es intr growth = .next u out) : out = es := by
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finishEvents ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finishEvents ran
    rename_i task isTask
    split at ran <;> try exact finishEvents ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Proof.Files.dequeueSignal s.external pid1 task info
    have next : Proof.Files.DeliveryReady k := (Proof.Files.dequeue_signal_frame (info := info) ready isTask).2
    have retry (later : Engine.deliverSignalsUpTo P fuel {s with external := k} pid1 es intr growth = .next u out) :=
      ih next later
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have action : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [action,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran <;> try exact retry ran
      cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
      have root : task.process = .namespaceInit := by simpa only [isTask,Option.map_some,Option.some.injEq] using ready.init
      change (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k}
        task.process _ es _ = .next u out at ran
      rw [root] at ran
      have noFatal {v : KernelState} {status forced} (global : v.external.hostFacts.nestedPidNamespace = .known false) :
          (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) v .namespaceInit status es forced ≠ .next u out := by
        intro killed
        let raw := if forced then v.external.clearUnkillable .namespaceInit else v.external
        have same : raw.hostFacts = v.external.hostFacts := by
          unfold raw KernelData.clearUnkillable
          repeat' first | rfl | split
        have gap := VM.fatal_global_init raw .namespaceInit status (by rw [same,global]; rfl)
        rw [Proof.Files.fatal_delivery_eq] at killed
        change (match runOutcome raw [] (Exit.fatal .namespaceInit status) with
          | .ok r => Step.Result.next {v with external := r.kernel} (es ++ r.events)
          | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u out at killed
        rw [gap] at killed
        contradiction
      exact False.elim (noFatal (v := {s with external := k}) next.root ran)

private theorem refreshEvents {result : Step.Result} {u : KernelState} {es out}
    (ran : Rseq.onUserReturn pid1 result = .next u out)
    (dispatch : ∀ {v emitted}, result = .next v emitted → emitted = es) : out = es := by
  cases result with
  | next v emitted =>
    simp only [Rseq.onUserReturn] at ran
    cases refreshed : Rseq.refreshIfNotified v.external pid1 with
    | error stop => rw [refreshed] at ran; cases stop <;> contradiction
    | ok next => rw [refreshed] at ran; cases ran; exact dispatch rfl
  | _ => cases ran

private theorem deliveredEvents {s u : KernelState} {es out}
    (ready : Proof.Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals P s pid1 es = .next u out) : out = es := by
  unfold Engine.deliverSignals at ran
  apply refreshEvents ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact signalEvents _ ready dispatch | exact finishEvents dispatch
  · exact finishEvents dispatch

/-- Returning to global init with the gate's signal dispositions cannot send further socket data.
A blocked or exiting call publishes the raw syscall event list directly. -/
theorem complete_pid1_events {s u : KernelState} {r : Result} {es}
    (ready : Proof.Files.DeliveryReady r.kernel)
    (nonRestore : ∀ context fp, r.outcome ≠ .restores context fp)
    (nonExec : ∀ entry stack, r.outcome ≠ .executes entry stack)
    (ran : Engine.completeSyscall P s pid1 r = .next u es) : es = r.events := by
  cases out : r.outcome with
  | restores context fp => exact (nonRestore _ _ out).elim
  | executes entry stack => exact (nonExec _ _ out).elim
  | blocked => exact (completeSyscall_blocked out ran).2.1
  | exits => exact (completeSyscall_exits out ran).2.1
  | returns value =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
    split at ran <;> try contradiction
    -- lean-x86: a returned restart code ends at one of two gaps.
    split at ran
    · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
    cases caller : r.kernel.pendingSyscall? pid1 with
    | none => simp [caller] at ran
    | some c =>
      simp only [caller] at ran
      apply deliveredEvents _ ran
      refine ⟨ready.root,?_,ready.actions⟩
      change ((r.kernel.setTask pid1 {c.task with phase := .user}).task? pid1).map Task.process = _
      rw [LinuxUserProofs.task?_setTask,ite_eq_left rfl]
      have old := ready.init
      rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
      exact old

end ProvableZdr.Gate.Contracts.Reply
