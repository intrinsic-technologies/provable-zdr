import P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution.CrossPage
import P256.Proofs.Field.Inverse.SafeGcd.Core.LinearShift.Machine.Program
import X86Proofs.Instructions.Branch.Triple
import P256.Proofs.Field.Inverse.SafeGcd.Values

namespace P256.Proofs.Field.Inverse.SafeGcd.Core.LinearShift.Machine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

theorem rest_l116d00 [Bindings] (code : CodeMap) :
    Rest (n := 53) code lifted (codeRange 0x111220 bytes_l116d00) (entryMap53 (live .l116d00))
      0 0x111220 bytes_l116d00 b_l116d00 := by
  exact Rest.cut

theorem block_l116d00 [Bindings] (code : CodeMap) (hcode : ∀ x ∈ fnCode, x ∈ code) :
    LiftedBlock code lifted .l116d00 :=
  Rest.liftedBlock (rest_l116d00 code) (List.cons_ne_nil _ _) fun x hx => hcode x (code_l116d00 x hx)
end P256.Proofs.Field.Inverse.SafeGcd.Core.LinearShift.Machine
