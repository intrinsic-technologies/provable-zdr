import ProvableZdr.Gate.Proof.EngineProjection.ReadPosition
import ProvableZdr.Gate.Proof.Machine.PrefixTransfers

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem written {k : KernelData} (file : FileId) (pos : Nat) (bytes : List UInt8) (cred : Credentials) :
    ((k.writeFile file pos bytes).removeFilePrivileges file cred).openFiles = k.openFiles :=
  (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.written_openFiles) k file pos bytes cred

private theorem writeOffset {k : KernelData} (file : FileId) (pos : Nat) (bytes : List UInt8) (cred : Credentials)
    (id : OpenFileId) (opened : OpenFile) {n : Nat} (bound : n ≤ maxFileOffset) :
    Keeps k (((k.writeFile file pos bytes).removeFilePrivileges file cred).setOpenFileOffset id opened n) := by
  constructor
  intro old key f inode row target
  apply setOffset (k := (k.writeFile file pos bytes).removeFilePrivileges file cred) _ id opened bound row target
  rwa [written]

/-- Both complete and partial regular writes install a signed position, including O_APPEND. -/
theorem writeEffect {k table} (ctx : Write.FileTarget.Context k table) (choice : Write.FileTarget.Choice k ctx) :
    Keeps k (Write.effect k (.file ctx) choice).kernel := by
  cases choice with
  | failedBeforeTransfer failure =>
    simp only [Write.effect,Files.file_write_eq]
    split <;> exact .same
  | transferred success =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact .same
    · apply writeOffset
      exact writeRange (Nat.pos_of_ne_zero (by assumption)) (Nat.le_trans success.count.bounded (Nat.le_of_eq success.regular.bound_eq))
  | stoppedDuringTransfer stopped =>
    simp only [Write.effect,Files.file_write_eq]
    split
    · exact .same (written ..)
    · apply writeOffset
      exact writeRange (Nat.pos_of_ne_zero (by assumption)) (Nat.le_trans stopped.written.property (Nat.le_of_eq stopped.regular.bound_eq))

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
