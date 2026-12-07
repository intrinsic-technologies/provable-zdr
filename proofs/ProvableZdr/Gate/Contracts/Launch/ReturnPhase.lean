import LinuxUserProofs.Step.Tasks
import LinuxUser.Rseq

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUserProofs Syscalls

private theorem cow_tasks (k : KernelData) (sid addr count) :
    (k.copyFilePages sid addr count).tasks = k.tasks := by
  have page (a : KernelData) (p : Nat) : ((a.copyFilePage sid p).getD a).tasks = a.tasks := by
    cases h : a.copyFilePage sid p with
    | none => rfl
    | some next =>
      unfold KernelData.copyFilePage at h
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨_,_,⟨_,_⟩,_,eq⟩ := h
      cases eq
      rfl
  have go (p n : Nat) (a : KernelData) :
      (KernelData.copyFilePages.go sid a p n).tasks = a.tasks := by
    induction n generalizing p a with
    | zero => rfl
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (page _ _) | apply ih | split
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

private theorem copy_tasks {k next : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some next) :
    next.tasks = k.tasks := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨t,_,_,_,_,_,rfl⟩ := ok
  exact cow_tasks k t.space addr bytes.length

private theorem field_tasks {base : BitVec 64} {failure : Stop}
    (fields : List (BitVec 64 × BitVec 32)) {k after : KernelData}
    (ran : fields.foldlM (fun current (offset,value) => do
      let some next := current.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) | throw failure
      return next) k = (.ok after : Except Stop KernelData)) : after.tasks = k.tasks := by
  induction fields generalizing k with
  | nil => cases ran; rfl
  | cons field rest ih =>
    obtain ⟨offset,value⟩ := field
    rw [List.foldlM_cons] at ran
    cases copied : k.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) with
    | none => simp only [copied] at ran; cases ran
    | some next =>
      simp only [copied,pure_bind] at ran
      exact (ih ran).trans (copy_tasks copied)

/-- Return-to-user rseq refresh preserves the selected thread's execution phase,
including when it copies all four rseq ID fields. -/
theorem refresh_task_phase {k after : KernelData} {tid : Tid}
    (ran : Rseq.refreshIfNotified k tid = .ok after) :
    (after.task? tid).map Task.phase = (k.task? tid).map Task.phase := by
  unfold Rseq.refreshIfNotified at ran
  split at ran <;> try (cases ran; rfl)
  unfold Rseq.refresh at ran
  split at ran <;> try (cases ran; rfl)
  split at ran
  · rename_i registration _
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    change (do
      let next ← (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid).foldlM
        (fun current (off,v) => do
          let some out := current.copyToUser (registration.address+off).toNat (littleEndianBytes v.toNat 4)
            | throw (.gap "rseq return-to-user access would force SIGSEGV or require a kernel page fault")
          return out) k
      return next.modifyTask tid fun t => {t with rseqNotify := false}) = (.ok after : Except Stop KernelData) at ran
    generalize h : (List.foldlM (m := Except Stop) _ k (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid) : Except Stop KernelData) = writes at ran
    cases writes with
    | error _ => contradiction
    | ok next =>
      cases ran
      have eq := field_tasks (base := registration.address) (after := next) _ h
      rw [task?_modifyTask]
      simp [Option.map_map,Function.comp_def,KernelData.task?,eq]
  · split at ran <;> cases ran <;> simp [task?_modifyTask,Rseq.clear,Option.map_map,Function.comp_def]

/-- Both restart-code outcomes of `Engine.completeSyscall` stop at a gap. -/
private theorem gap_ite_ne_next {c : Prop} [Decidable c] {a b} {u : KernelState} {es : List Event} :
    (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
  by_cases h : c <;> simp [h]

/-- After a signal-quiet syscall return, refreshed rseq fields leave the
caller in user mode and preserve the actual return register. -/
theorem syscall_return_user {p : Machine.Platform} {s u : KernelState} {r : Syscalls.Result} {es value tid}
    (returns : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (done : Engine.completeSyscall p s tid r = .next u es) :
    (u.external.task? tid).map Task.phase = some .user ∧
      (Machine.ThreadContext.capture u).get .rax = value := by
  simp only [Engine.completeSyscall,returns,Rseq.guardTransition] at done
  split at done <;> try contradiction
  split at done
  · exact absurd done gap_ite_ne_next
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
    cases refreshed : Rseq.refreshIfNotified ret.external tid with
    | error stop => rw [refreshed] at done; cases stop <;> contradiction
    | ok kernel =>
      rw [refreshed] at done
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj done
      refine ⟨(refresh_task_phase refreshed).trans (by simp [lookup]),?_⟩
      change (parent.entry.context.set .rax value).get .rax = value
      simp [Machine.ThreadContext.get,Machine.ThreadContext.set]

end ProvableZdr.Gate.Proof
