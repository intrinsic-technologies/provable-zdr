import ProvableZdr.Gate.Contracts.CallSetup.ReturnNotify
import LinuxUserProofs.Step.Tasks

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

private def phases (k : KernelData) : Option Tid × (Tid → Option Task.Phase) :=
  (k.current,fun tid => (k.task? tid).map Task.phase)

private theorem changed_flag (k : KernelData) (tid : Tid) (f : Task → Task)
    (same : ∀ task, (f task).phase = task.phase) : phases (k.modifyTask tid f) = phases k := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext other
    change ((k.modifyTask tid f).task? other).map Task.phase = (k.task? other).map Task.phase
    rw [task?_modifyTask]
    split
    · subst other
      cases k.task? tid <;> simp [same]
    · rfl

private theorem page_context (k : KernelData) (sid page) :
    phases ((k.copyFilePage sid page).getD k) = phases k := by
  cases copy : k.copyFilePage sid page with
  | none => rfl
  | some next =>
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at copy
    obtain ⟨sp,_,⟨mapping,b⟩,_,eq⟩ := copy
    cases eq
    rfl

private theorem copy_context {k u : KernelData} {addr bytes}
    (copy : k.copyToUser addr bytes = some u) : phases u = phases k := by
  have go (sid) (page pages : Nat) (base : KernelData) :
      phases (KernelData.copyFilePages.go sid base page pages) = phases base := by
    induction pages generalizing page base with
    | zero => rfl
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact (ih _ _).trans (page_context ..) | split
  unfold KernelData.copyToUser at copy
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
  obtain ⟨task,_,space,_,b,_,rfl⟩ := copy
  change phases (k.copyFilePages task.space addr bytes.length) = phases k
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply go

private theorem fields_context {base : BitVec 64} {failure : Stop}
    (fields : List (BitVec 64 × BitVec 32)) {k after : KernelData}
    (ran : fields.foldlM (fun current (offset,value) => do
      let some next := current.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) | throw failure
      return next) k = (.ok after : Except Stop KernelData)) : phases after = phases k := by
  induction fields generalizing k with
  | nil => cases ran; rfl
  | cons field rest ih =>
    obtain ⟨offset,value⟩ := field
    rw [List.foldlM_cons] at ran
    cases copied : k.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) with
    | none => simp only [copied] at ran; cases ran
    | some next =>
      simp only [copied,pure_bind] at ran
      exact (ih ran).trans (copy_context copied)

private theorem refreshed {k after : KernelData} {tid} (ran : Rseq.refresh k tid = .ok after) :
    phases after = phases k := by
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
      exact (changed_flag next tid (fun t => {t with rseqNotify := false}) (fun _ => rfl)).trans (fields_context (base := registration.address) _ h)
  · split at ran <;> cases ran <;> first | rfl | exact changed_flag _ _ _ (fun _ => rfl)

/-- Even when a registration triggers four actual user-memory writes, a
return to user mode retains the selected task, every task phase and the captured thread context. -/
theorem user_return_context {s u : KernelState} {tid es out}
    (ran : Rseq.onUserReturn tid (.next s es) = .next u out) :
    u.external.current = s.external.current ∧
      (∀ t, (u.external.task? t).map Task.phase = (s.external.task? t).map Task.phase) ∧
      Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
  simp only [Rseq.onUserReturn] at ran
  cases check : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [check] at ran; cases stop <;> contradiction
  | ok next =>
    rw [check] at ran
    cases ran
    have eq : phases next = phases s.external := by
      unfold Rseq.refreshIfNotified at check
      split at check
      · exact refreshed check
      · cases check; rfl
    exact ⟨congrArg Prod.fst eq,fun t => congrFun (congrArg Prod.snd eq) t,rfl⟩

end ProvableZdr.Gate.Proof.CallSetup
