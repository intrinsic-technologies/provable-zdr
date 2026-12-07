import P256.Proofs.Field.Inverse.SafeGcd.Correction.Execution.CrossPage
import P256.Proofs.Field.Inverse.SafeGcd.Core.LinearCombination.Machine.Program
import P256.Proofs.Field.Inverse.SafeGcd.Frame

namespace P256.Proofs.Field.Inverse.SafeGcd.Core.LinearCombination.Machine

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift

namespace LinearCombination

def frameInfo : PreVMRefine.FrameInfo where
  entry := 0x111220
  frameBytes := 0x70
  stackBytes := some 0x70
  slots := [(3, 0x30), (5, 0x8), (12, 0x28), (13, 0x20), (14, 0x18), (15, 0x10)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 51]
  clobbers := [0, 1, 2, 6, 8, 9, 10, 11]
  callSlots := []

@[refine_layout] def frameAtG0 : Label.G0 → PreVMRefine.Activation → List PreVMRefine.Atom
  | .l116d00 => fun fr =>
      [.gpr 4 fr.rsp, .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx, .gpr 5 fr.rbp,
       .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13,
       .gpr 14 fr.r14, .gpr 15 fr.r15, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116d0e => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx,
       .gpr 5 fr.rbp, .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12,
       .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116d4e => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 5 fr.rbp, .gpr 6 fr.rsi,
       .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 11 fr.rdx, .gpr 12 fr.r12, .gpr 13 fr.r13,
       .gpr 14 fr.r14, .gpr 15 fr.r15, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116d95 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8,
       .gpr 11 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116de3 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 11 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116e0f => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .gpr 11 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116e59 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116e9d => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116eb9 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116ede => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116f0b => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116f39 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116f67 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116fbb => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l116fd8 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l11700a => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l117033 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l117072 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l117080 => fun fr =>
      [.gpr 4 (fr.rsp - 0x70), .reg 22 ⟨1, 0⟩, .gpr 7 fr.rdi, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x70) 0x70,
       .fact (fr.low.toNat + 0x70 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]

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

end LinearCombination

end P256.Proofs.Field.Inverse.SafeGcd.Core.LinearCombination.Machine
