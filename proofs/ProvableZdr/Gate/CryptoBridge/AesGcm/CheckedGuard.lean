import ProvableZdr.Gate.CryptoBridge.AesGcm.RowStep
import ProvableZdr.Gate.CryptoBridge.AesGcm.Body.Lifted
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorAccess

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs

/-- A reached scalar instruction selects a single frozen row with the exact
lifted RAM effect and a valid process guard for every input to the step. -/
theorem ordinary_row_at_cursor {lab : Label} {pc pre e reads args localMem start mem}
    (atOp : AtOperation Extracted.programImage (.exec pc pre e reads) args localMem
      (program.blocks lab) start mem) (ordinary : repeatSites.lookup pc.toNat = none)
    {r k} (guard : pre r) (acc : OperandAccess r k (e r)) :
    ∃ row, AesGcmBody.table.lookup pc.toNat = some row ∧ row.ramEffect = e ∧
      ∀ i : StepInputs, row.guard (attemptState k i.bits) := by
  apply AesGcmBody.table.ordinaryRowAt
  · have checked := (program_effects lab).atOperation atOp
    simpa only [OperationEffect, liftedEffect?, ordinary] using checked
  · intro row found i
    apply (program_guards lab).atOperation atOp found _ guard (acc.attempt i)
    intro op hit
    simpa using (List.lookup_eq_none_iff.mp ordinary (pc.toNat, op) hit)

end ProvableZdr.Gate.CryptoBridge.AesGcm
