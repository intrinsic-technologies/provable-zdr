import P256.Proofs.Projective.Add.Output.CopyY
import P256.Proofs.Ecdh.PointAdd.Output.Forget

open P256.Proofs.Common.Field.Montgomery.Schoolbook (memLoad_memStore_rangeApart)
set_option autoImplicit false
open P256.Proofs.Common.Field (AdvanceTriple)
namespace P256.Proofs.Projective.Add.Output
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines
open P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem copy_y_block_timed [Bindings] (boundary : ReturnBoundary) (hout : ¬ InProgram boundary.rip) :
    _root_.Crypto.TracedBlock (fun _ => some []) boundary (Copy32.Pre 0x105cd1 (fun s => (Operand.reg 4 : Operand 64).read s + 8) (fun s => (Operand.reg 3 : Operand 64).read s + 32))
      (codeRange 0x105cd1 copyYBytes) (Copy32.effect 0x105cf5 (fun s => (Operand.reg 4 : Operand 64).read s + 8) (fun s => (Operand.reg 3 : Operand 64).read s + 32)) 8 :=
  (copy_y_block_checked boundary hout _ (_root_.Crypto.BlockRow.ignore copyYRows).checked).forget

end P256.Proofs.Projective.Add.Output
