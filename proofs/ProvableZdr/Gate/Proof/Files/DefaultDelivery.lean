import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private theorem finish_frame {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted = .next u out) :
    CopyFrame s.external u.external := by
  rw [finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_,_⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : CopyFrame s.external u.external := by
  split at ran
  · exact (CopyFrame.modifyTask _ _ _).trans (finish_frame ran)
  · exact finish_frame ran

/-- An accepted pending-signal delivery pass returns, drops a signal,
or calls the fatal exit path. Dequeuing the signal preserves the root
namespace, the init task's group and the installed signal dispositions. -/
theorem delivery_up_to_frame {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) : CopyFrame s.external u.external := by
  have fold {k v} (scan : KernelFrame.Scan k v) : CopyFrame k v := by
    induction scan with
    | refl => exact .refl _
    | clearWake => exact .modifyTask _ _ _
    | dequeue safe row info => exact (dequeue_signal_frame (info := info) safe row).1
    | fatal safe edge => exact fatal_delivery_frame safe.root (Option.map_eq_some_iff.mp safe.init) edge
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact fold (KernelFrame.signalScan fuel ready ran)

private theorem with_refresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → CopyFrame s.external v.external) : CopyFrame s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (user_return_frame run)
  | _ => cases run

/-- Signal delivery with default dispositions also includes the subsequent
rseq user-memory refresh. -/
theorem default_delivery_frame {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) : CopyFrame s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply with_refresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact delivery_up_to_frame _ ready dispatch | exact finish_frame dispatch
  · exact finish_frame dispatch

/-- On a returning syscall the actual resumed caller may have pending signals.
Default or ignored dispositions and a live global init suffice for the
filesystem and socket frame throughout completion. -/
theorem default_complete_frame {p : Machine.Platform} {s u : KernelState} {r : Result} {tid es val}
    (out : r.outcome = .returns val) (ready : DeliveryReady r.kernel)
    (ran : Engine.completeSyscall p s tid r = .next u es) : CopyFrame r.kernel u.external := by
  simp only [Engine.completeSyscall,out,Rseq.guardTransition] at ran
  split at ran <;> try contradiction
  split at ran
  · exact absurd ran ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp [caller] at ran
  | some c =>
    simp only [caller] at ran
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry val)
    have active : DeliveryReady resumed.external := by
      refine ⟨ready.root,?_,ready.actions⟩
      change ((r.kernel.setTask tid {c.task with phase := .user}).task? pid1).map _ = _
      rw [LinuxUserProofs.task?_setTask]
      split
      · subst tid
        have old := ready.init
        rw [show r.kernel.task? pid1 = some c.task from Option.get_mem c.present] at old
        exact old
      · exact ready.init
    exact (CopyFrame.setTask r.kernel tid _).trans (default_delivery_frame active ran)

end ProvableZdr.Gate.Proof.Files
