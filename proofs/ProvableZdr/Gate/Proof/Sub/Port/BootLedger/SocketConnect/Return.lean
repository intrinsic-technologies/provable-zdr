import ProvableZdr.Gate.Contracts.Launch.ReturnPhase
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.LinuxLemmas.Syscall

/-! # Boot ledger: a signal-quiet syscall return, exactly

`quiet_return`: a `.returns value` outcome for a caller with no deliverable signal and no rseq
refresh request is exactly `resumeSyscall` with `entry.complete value`, and the edge's events are
the handler's. -/

namespace ProvableZdr.Gate.Proof.Boot.K2c
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

theorem capture_installUser (ctx : Machine.ThreadContext) (s : KernelState) :
    Machine.ThreadContext.capture (ctx.installUser s) = ctx := by
  cases ctx; rfl

theorem quiet_return {p : Machine.Platform} {s u : KernelState} {r : Syscalls.Result} {es value tid}
    (returns : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (calm : ∀ t, r.kernel.task? tid = some t → t.rseqNotify = false)
    (done : Engine.completeSyscall p s tid r = .next u es) :
    ∃ parent : KernelData.PendingSyscall r.kernel tid, r.kernel.pendingSyscall? tid = some parent ∧
      u = Engine.resumeSyscall {s with external := r.kernel} parent (parent.entry.complete value) ∧
      es = r.events := by
  simp only [Engine.completeSyscall,returns,Rseq.guardTransition] at done
  split at done <;> try contradiction
  split at done
  · exact absurd done ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases saved : r.kernel.pendingSyscall? tid with
  | none => simp [saved] at done
  | some parent =>
    simp only [saved] at done
    let ret := Engine.resumeSyscall {s with external := r.kernel} parent (Engine.returnFromSyscall parent.entry value)
    have lookup : ret.external.task? tid = some {parent.task with phase := .user} := by
      simp [ret,Engine.resumeSyscall,task?_setTask]
    have signals : ({parent.task with phase := .user} : Task).signalPending = false :=
      quiet parent.task (Option.get_mem parent.present)
    change Engine.deliverSignals p ret tid r.events = .next u es at done
    simp only [Engine.deliverSignals,lookup,signals,Bool.false_eq_true,ite_false] at done
    change Rseq.onUserReturn tid (.next ret r.events) = .next u es at done
    simp only [Rseq.onUserReturn] at done
    have notify : parent.task.rseqNotify = false :=
      calm parent.task (Option.get_mem parent.present)
    have refreshed : Rseq.refreshIfNotified ret.external tid = .ok ret.external := by
      unfold Rseq.refreshIfNotified
      simp [lookup, notify]
      try (intros; simp_all)
    rw [refreshed] at done
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj done
    exact ⟨parent, rfl, rfl, rfl⟩

end ProvableZdr.Gate.Proof.Boot.K2c
