import ProvableZdr.Gate.Contracts.Sink.WaitCopy
import LinuxUser.Rseq

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

private theorem field_copies {base : BitVec 64} {failure : Stop}
    (fields : List (BitVec 64 × BitVec 32)) {k after : KernelData}
    (ran : fields.foldlM (fun current (offset,value) => do
      let some next := current.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) | throw failure
      return next) k = (.ok after : Except Stop KernelData)) : pipeTables after = pipeTables k := by
  induction fields generalizing k with
  | nil => cases ran; rfl
  | cons field rest ih =>
    obtain ⟨offset,value⟩ := field
    rw [List.foldlM_cons] at ran
    cases copied : k.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) with
    | none => simp only [copied] at ran; cases ran
    | some next =>
      simp only [copied, pure_bind] at ran
      exact (ih ran).trans (wait_copy_tables copied)

/-- Even a registered rseq area can only receive the four user-memory ID
stores. COW on those stores preserves the pipe and open-description tables. -/
theorem refresh_tables {k after : KernelData} {tid} (ran : Rseq.refresh k tid = .ok after) :
    pipeTables after = pipeTables k := by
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
      exact field_copies (base := registration.address) (after := next) _ h
  · split at ran <;> cases ran <;> rfl

theorem refresh_if_notified_tables {k after : KernelData} {tid} (ran : Rseq.refreshIfNotified k tid = .ok after) :
    pipeTables after = pipeTables k := by
  unfold Rseq.refreshIfNotified at ran
  split at ran
  · exact refresh_tables ran
  · cases ran; rfl

end ProvableZdr.Gate.Contracts.Sink
