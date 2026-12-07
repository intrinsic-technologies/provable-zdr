import P256.Proofs.Field.Inverse.Tail.OutputCopy
import P256.Proofs.Sec1.SquareRoot.OutputCopy
import P256.Proofs.Projective.Multiply.Machine.Lookup.Select.Finish.Copy
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import X86Proofs.Lift.Lockstep

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open X86 X86.Machine X86.UserProcess X86Proofs
open P256.Spec.Program P256.Spec.Program.Routines
attribute [local instance] bodyBindings

open P256.Proofs.Projective.Multiply.Machine.Lookup.Select in
theorem multiplyLookupTrace (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock table.guardedRamWrites? boundary FinishCopyPre (codeRange 0x1143bf finishCopyBytes) finishCopyEffect 9 :=
  finish_copy_checked boundary hout _ (by check_block_rows finish_copyRows)

end ProvableZdr.Gate.CryptoBridge.P256Body
