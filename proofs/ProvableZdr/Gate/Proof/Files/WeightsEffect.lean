import ProvableZdr.Gate.Proof.Files.WeightsStorage
import ProvableZdr.Gate.Proof.Files.WriteMetadata
import LinuxUserProofs.VM.SyscallCommon

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The write loop bounds the effective file position and the count admitted
by Linux. The zero-count cases do not allocate or write a page. -/
def WeightsCountBound (position count : Nat) : Prop :=
  0 < count → position + count ≤ weightsBytes

theorem weights_strip_frame {first k} (old : WeightsStorage first k) (ro : modelReadOnly k)
    (cred : Credentials) :
    WeightsStorage first (k.removeFilePrivileges 7 cred) ∧ WeightsFileFrame first k (k.removeFilePrivileges 7 cred) := by
  refine ⟨⟨old.cursor,old.contents⟩,⟨rfl,rfl,?_,fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩
  intro i
  by_cases same : i = 7
  · subst i; exact remove_file_privileges_model_lookup ro 7 cred
  · change (k.fileSystem.metadata.modify 7 _)[i]? = k.fileSystem.metadata[i]?
    simp [Std.TreeMap.getElem?_modify,Ne.symm same]

private theorem write_frame {first k table} (old : WeightsStorage first k) (ro : modelReadOnly k)
    (ctx : Write.FileTarget.Context k table) (model : ctx.file = 7)
    (regular : WriteRegularContext k ctx.toTransfer) (count : Nat)
    (fits : WeightsCountBound regular.effectivePosition count) :
    let u := (k.writeFile ctx.file regular.effectivePosition (writeTransferBytes k ctx.toTransfer count)).removeFilePrivileges ctx.file ctx.credentials
    WeightsStorage first u ∧ WeightsFileFrame first k u := by
  let data := writeTransferBytes k ctx.toTransfer count
  have wrote : WeightsStorage first (k.writeFile 7 regular.effectivePosition data) ∧
      WeightsFileFrame first k (k.writeFile 7 regular.effectivePosition data) := by
    cases count with
    | zero =>
      have empty : data = [] := rfl
      rw [empty]
      exact ⟨old,.refl _⟩
    | succ n =>
      have size : data.length ≤ n+1 := LinuxUserProofs.VM.readPrefix_length ..
      exact weights_write_file old _ _ (Nat.le_trans (Nat.add_le_add_left size _) (fits (Nat.zero_lt_succ _)))
  have ro' : modelReadOnly (k.writeFile 7 regular.effectivePosition data) :=
    fun md found => ro md ((wrote.2.metadata 7).symm.trans found)
  obtain ⟨store,frame⟩ := weights_strip_frame wrote.1 ro' ctx.credentials
  simp only [model]
  exact ⟨store,wrote.2.trans frame⟩

/-- On every admitted regular-file result, including an error after a partial
transfer, the Linux write effect preserves all bytes on pages below `first`. -/
theorem weights_write_effect {first k table} (old : WeightsStorage first k) (ro : modelReadOnly k)
    (ctx : Write.FileTarget.Context k table) (model : ctx.file = 7)
    (choice : Write.FileTarget.Choice k ctx)
    (fits : ∀ (r : WriteRegularContext k ctx.toTransfer) n, 0 < n → n ≤ r.bound →
      (Write.effect k (.file ctx) choice).value = BitVec.ofNat 64 n → r.effectivePosition + n ≤ weightsBytes) :
    let u := (Write.effect k (.file ctx) choice).kernel
    WeightsStorage first u ∧ WeightsFileFrame first k u := by
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,file_write_eq]
    split
    · simpa only [model,Effect.returning] using weights_strip_frame old ro ctx.credentials
    · exact ⟨old,.refl _⟩
  | transferred success =>
    simp only [Write.effect,file_write_eq]
    split
    · exact ⟨old,.refl _⟩
    · rename_i positive
      obtain ⟨storage,frame⟩ := write_frame old ro ctx model success.regular success.count.val
        (fun nonzero => fits _ _ nonzero success.count.bounded (by simp [Write.effect,file_write_eq,positive]; rfl))
      exact ⟨⟨storage.cursor,storage.contents⟩,⟨frame.dirs,frame.next,frame.metadata,frame.others,frame.bytes⟩⟩
  | stoppedDuringTransfer stopped =>
    obtain ⟨storage,frame⟩ := write_frame old ro ctx model stopped.regular stopped.written.val
      (fun nonzero => fits _ _ nonzero stopped.written.property (by
        simp [Write.effect,file_write_eq,Nat.ne_of_gt nonzero]; rfl))
    simp only [Write.effect,file_write_eq]
    split <;> exact ⟨⟨storage.cursor,storage.contents⟩,⟨frame.dirs,frame.next,frame.metadata,frame.others,frame.bytes⟩⟩

end ProvableZdr.Gate.Proof.Files
