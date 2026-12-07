import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import AesGcm.Proofs.CFG.Refine.Contract
import AesGcm.Proofs.CFG.Refine.Lemma.SysVEntry

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

namespace Fn1084e0

def frameInfo : Refine.FrameInfo where
  entry := 0x300084e0
  frameBytes := 0x908
  stackBytes := some 0xa80
  slots := [(3, 0x30), (5, 0x8), (12, 0x28), (13, 0x20), (14, 0x18), (15, 0x10)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  callSlots := [(0x31001208, 0x30003f00), (0x31001210, 0x30003880), (0x31001230, 0x30001230)]

@[aes_refine_layout] def frameAtG6 : Label.G6 → Refine.Activation → List Refine.Atom
  | .l1084e0 => fun fr =>
      [.gpr 4 fr.rsp, .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx, .gpr 5 fr.rbp,
       .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13,
       .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0xa80) 0xa80,
       .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l108520 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rsi, .gpr 5 fr.rbp, .gpr 12 fr.r12,
       .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001230 8,
       .mem 0x31001230 64 0x30001230, .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l10856d => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rsi, .gpr 5 fr.rbp, .gpr 12 fr.r12,
       .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001230 8,
       .mem 0x31001230 64 0x30001230, .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l108590 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rsi, .gpr 5 fr.rbp, .gpr 12 fr.r12,
       .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1085da => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .gpr 3 fr.rsi, .gpr 5 fr.rbp, .gpr 12 fr.r12,
       .gpr 13 fr.r13, .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l108600 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l108728 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1087a5 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l108e98 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l108fa2 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l109010 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l10902f => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l109037 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1090d1 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1090e0 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l109326 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l10932e => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1093a3 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l109509 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l10956a => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1095b0 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l1095ed => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001210 8, .mem 0x31001210 64 0x30003880,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001cb8 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001210)]
  | .l109618 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l109739 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l109867 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l109961 => fun fr =>
      [.gpr 4 (fr.rsp - 0x908), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xa80) 0xa80, .fact (fr.low.toNat + 0xa80 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | _ => fun _ => []

@[aes_refine_layout] def frameAt : Label → Refine.Activation → List Refine.Atom
  | .g6 l => frameAtG6 l
  | _ => fun _ => []

section Contract

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {Ctx : Type}

end Contract

end Fn1084e0

end AesGcm.Proofs.Machine.LIR
