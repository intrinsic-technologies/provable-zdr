import ProvableZdr.Gate.Contracts.Wire.ScatterReadback
import ProvableZdr.Gate.Contracts.Cleanup.ReturnValue
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUser.Syscalls

private def ReadReturnFrame (tid : Tid) (k u : KernelData) : Prop :=
  KeepsReadable k u ∧ (u.task? tid).map Task.space = (k.task? tid).map Task.space

private theorem refresh_return_frame {k u tid} (refresh : Rseq.refreshIfNotified k tid = .ok u) :
    ReadReturnFrame tid k u := by
  have refl (k : KernelData) : ReadReturnFrame tid k k := ⟨fun _ _ h => h,rfl⟩
  unfold Rseq.refreshIfNotified at refresh
  split at refresh
  · apply Proof.Files.refresh_relation (ReadReturnFrame tid) refl
      (fun a b => ⟨fun sid p h => b.1 sid p (a.1 sid p h),b.2.trans a.2⟩) _ _ _ refresh
    · intro source dest addr bs copy
      refine ⟨copyToUser_keeps_readable copy,?_⟩
      simp only [KernelData.task?,(Attempt.copyToUser_frame copy).1.tasks]
    all_goals
      intro before t
      refine ⟨fun _ _ h => h,?_⟩
      rw [task?_modifyTask]
      split <;> first | rfl | (subst t; cases before.task? tid <;> rfl)
  · cases refresh; apply refl

/-- The signal-quiet syscall completion and its rseq refresh preserve the caller's
address-space ID and the readability of every page the handler returned. -/
theorem completed_read_memory {s u : KernelState} {r : Result} {tid es v t a}
    (out : r.outcome = .returns v) (caller : r.kernel.task? tid = some t)
    (quiet : t.signalPending = false) (step : Engine.completeSyscall P s tid r = .next u es)
    (positive : 0 < v.toInt) (range : a + v.toInt.toNat ≤ AddressSpace.userAddressLimit)
    (readable : ReadablePrefix r.kernel t.space a v.toInt.toNat) :
    ∃ bs, memory u tid a v.toInt.toNat = some bs ∧ bs.size = v.toInt.toNat := by
  simp only [Engine.completeSyscall,out,Rseq.guardTransition] at step
  split at step <;> try contradiction
  split at step
  · exact absurd step ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases pending : r.kernel.pendingSyscall? tid with
  | none => simp [pending] at step
  | some ref =>
    simp only [pending] at step
    have source : r.kernel.task? tid = some ref.task := Option.get_mem ref.present
    cases Option.some.inj (source.symm.trans caller)
    let resumed := Engine.resumeSyscall {s with external := r.kernel} ref (Engine.returnFromSyscall ref.entry v)
    have present : resumed.external.task? tid = some {ref.task with phase := .user} := by
      simp [resumed,Engine.resumeSyscall,task?_setTask]
    change Engine.deliverSignals P resumed tid r.events = .next u es at step
    have noSignal : ({ref.task with phase := .user} : LinuxUser.Task).signalPending = false := quiet
    simp only [Engine.deliverSignals,present,noSignal,Bool.false_eq_true,ite_false] at step
    change Rseq.onUserReturn tid (.next resumed r.events) = .next u es at step
    simp only [Rseq.onUserReturn] at step
    cases updated : Rseq.refreshIfNotified resumed.external tid with
    | error stop => rw [updated] at step; cases stop <;> contradiction
    | ok k =>
      rw [updated] at step
      cases step
      obtain ⟨keep,space⟩ := refresh_return_frame updated
      rw [present,Option.map_some] at space
      obtain ⟨task,found,sid⟩ := Option.map_eq_some_iff.mp space
      have all (i) (hi : i < v.toInt.toNat) : MappedRead k task.space ((a+i)/BackingStore.pageSize) := by
        rw [sid]
        exact keep _ _ (readable i hi)
      obtain ⟨sp,lookup,_⟩ := all 0 (by omega)
      apply memory_of_readable_pages found lookup
      intro i hi
      obtain ⟨sp',look,ok⟩ := all i hi
      cases Option.some.inj (look.symm.trans lookup)
      exact ⟨by unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega,ok⟩

end ProvableZdr.Gate.Contracts.Wire
