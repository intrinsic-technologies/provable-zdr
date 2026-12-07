import P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution.CrossPage
import P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Machine.Program
import P256.Proofs.Field.Inverse.SafeGcd.Frame

namespace P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Machine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

namespace Modular

def frameInfo : PreVMRefine.FrameInfo where
  entry := 0x1116c0
  frameBytes := 0xa8
  stackBytes := some 0x120
  slots := [(3, 0x30), (5, 0x8), (12, 0x28), (13, 0x20), (14, 0x18), (15, 0x10)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 51]
  clobbers := []
  callSlots := []

@[refine_layout] def frameAtG0 : Label.G0 → PreVMRefine.Activation → List PreVMRefine.Atom
  | .l1171a0 => fun fr =>
      [.gpr 4 fr.rsp, .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx, .gpr 5 fr.rbp,
       .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13,
       .gpr 14 fr.r14, .gpr 15 fr.r15, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x120) 0x120,
       .fact (fr.low.toNat + 0x120 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | _ => fun _ => []

@[refine_layout] def frameAt : Label → PreVMRefine.Activation → List PreVMRefine.Atom
  | .g0 l => frameAtG0 l

@[refine_layout] def doneAt (fr : PreVMRefine.Activation) : List PreVMRefine.Atom :=
  [.gpr 4 (fr.rsp + 8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rbx, .gpr 5 fr.rbp, .gpr 12 fr.r12,
   .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15]

abbrev Post (fr : PreVMRefine.Activation) (footprint : List Prelude.MemoryRegion)
    (t : RamState) : Prop :=
  FrameCompat.Post frameInfo fr footprint t

section Contract

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {Ctx : Type}

end Contract

end Modular

end P256.Proofs.Field.Inverse.SafeGcd.Core.ModularShift.Machine
