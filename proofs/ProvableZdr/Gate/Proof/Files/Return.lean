import ProvableZdr.Gate.Proof.Files.UserCopy
import LinuxUser.Rseq
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUser.Syscalls

private theorem field_copies (R : KernelData → KernelData → Prop) (refl : ∀ k, R k k)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (copy : ∀ {k u addr bs}, KernelData.copyToUser k addr bs = some u → R k u) {base : BitVec 64} {failure : Stop}
    (fields : List (BitVec 64 × BitVec 32)) {k after : KernelData}
    (ran : fields.foldlM (fun current (offset,value) => do
      let some next := current.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) | throw failure
      return next) k = (.ok after : Except Stop KernelData)) : R k after := by
  induction fields generalizing k with
  | nil => cases ran; exact refl _
  | cons field rest ih =>
    obtain ⟨offset,value⟩ := field
    rw [List.foldlM_cons] at ran
    cases copied : k.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) with
    | none => simp only [copied] at ran; cases ran
    | some next =>
      simp only [copied, pure_bind] at ran
      exact trans (copy copied) (ih ran)

/-- Compose a kernel relation across the four possible rseq memory stores and
the two task bookkeeping updates performed by a return to user space. -/
theorem refresh_relation (R : KernelData → KernelData → Prop) (refl : ∀ k, R k k)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (copy : ∀ {k u addr bs}, KernelData.copyToUser k addr bs = some u → R k u)
    (clear : ∀ k t, R k (k.modifyTask t Rseq.clear))
    (unnotify : ∀ k t, R k (k.modifyTask t fun t => {t with rseqNotify := false}))
    {k after : KernelData} {tid} (ran : Rseq.refresh k tid = .ok after) : R k after := by
  unfold Rseq.refresh at ran
  split at ran <;> try (cases ran; exact refl _)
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
      exact trans (field_copies R refl trans copy (base := registration.address) (after := next) _ h) (unnotify _ _)
  · split at ran <;> cases ran <;> first | exact refl _ | exact clear _ _

/-- Even a registered rseq area can only receive the four user-memory ID
stores. Copy-on-write preserves the file-ID bound and the socket table. -/
theorem refresh_frame {k after : KernelData} {tid} (ran : Rseq.refresh k tid = .ok after) :
    CopyFrame k after := by
  exact refresh_relation CopyFrame CopyFrame.refl CopyFrame.trans copy_frame
    (fun _ _ => .modifyTask _ _ _) (fun _ _ => .modifyTask _ _ _) ran

theorem refresh_if_notified_frame {k after : KernelData} {tid} (ran : Rseq.refreshIfNotified k tid = .ok after) :
    CopyFrame k after := by
  unfold Rseq.refreshIfNotified at ran
  split at ran
  · exact refresh_frame ran
  · cases ran; exact .refl _

theorem user_return_frame {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) :
    CopyFrame s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k => rw [ran] at step; cases step; exact refresh_if_notified_frame ran

theorem quiet_delivery_frame {p : Machine.Platform} {s u : KernelState} {tid t es out interrupted growths}
    (found : s.external.task? tid = some t) (quiet : t.signalPending = false)
    (step : Engine.deliverSignals p s tid es interrupted growths = .next u out) :
    CopyFrame s.external u.external := by
  simp only [Engine.deliverSignals,found,quiet,Bool.false_eq_true,ite_false] at step
  cases interrupted with
  | none => exact user_return_frame step
  | some saved =>
    obtain ⟨nr,code⟩ := saved
    exact user_return_frame (s := Engine.settleInterrupted s nr code none) step

theorem quiet_complete_frame {p : Machine.Platform} {s u : KernelState} {r : Result} {tid es value}
    (returned : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? tid = some t → t.signalPending = false)
    (done_ : Engine.completeSyscall p s tid r = .next u es) :
    CopyFrame r.kernel u.external := by
  simp only [Engine.completeSyscall,returned,Rseq.guardTransition] at done_
  split at done_ <;> try contradiction
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp [caller] at done_
  | some t =>
    simp only [caller] at done_
    let resumed := Engine.resumeSyscall {s with external := r.kernel} t (Engine.returnFromSyscall t.entry value)
    have present : resumed.external.task? tid = some {t.task with phase := .user} := by
      simp [resumed,Engine.resumeSyscall,LinuxUserProofs.task?_setTask]
    exact (CopyFrame.setTask r.kernel tid _).trans
      (quiet_delivery_frame (s := resumed) present (quiet t.task (Option.get_mem t.present)) done_)

end ProvableZdr.Gate.Proof.Files
