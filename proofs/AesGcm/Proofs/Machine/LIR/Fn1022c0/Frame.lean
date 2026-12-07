import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import AesGcm.Proofs.CFG.Refine.Contract
import AesGcm.Proofs.CFG.Refine.Lemma.SysVEntry

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

namespace Fn1022c0

def frameInfo : Refine.FrameInfo where
  entry := 0x300022c0
  frameBytes := 0xd8
  stackBytes := some 0x950
  slots := [(3, 0x30), (5, 0x8), (12, 0x28), (13, 0x20), (14, 0x18), (15, 0x10)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  callSlots := [(0x31001208, 0x30003f00), (0x31001210, 0x30003880), (0x31001228, 0x30003eb0), (0x31001230, 0x30001230)]

@[aes_refine_layout] def frameAtG1 : Label.G1 → Refine.Activation → List Refine.Atom
  | .l1022c0 => fun fr =>
      [.gpr 4 fr.rsp, .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx, .gpr 5 fr.rbp,
       .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13,
       .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1022f9 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 2 fr.rdx, .gpr 5 fr.rcx, .gpr 6 fr.rsi,
       .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13, .gpr 15 fr.r15,
       .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001228 8,
       .mem 0x31001228 64 0x30003eb0, .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l10235c => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .gpr 12 fr.rdi, .gpr 13 fr.r9,
       .gpr 15 fr.r8, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
       .mem (fr.rsp - 0x88) 64 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l102388 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .gpr 13 fr.r9, .gpr 15 fr.r8,
       .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
       .mem (fr.rsp - 0x98) 64 fr.r8, .mem (fr.rsp - 0x88) 64 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001228 8,
       .mem 0x31001228 64 0x30003eb0, .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1023e9 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .gpr 13 fr.r9, .gpr 15 fr.r8,
       .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩,
       .mem (fr.rsp - 0x98) 64 fr.r8, .mem (fr.rsp - 0x88) 64 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001228 8,
       .mem 0x31001228 64 0x30003eb0, .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l102425 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .gpr 13 fr.r9, .reg 39 ⟨32, fr.mxcsr⟩,
       .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8,
       .mem (fr.rsp - 0x88) 64 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | _ => fun _ => []

@[aes_refine_layout] def frameAtG2 : Label.G2 → Refine.Activation → List Refine.Atom
  | .l102470 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩,
       .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8,
       .mem (fr.rsp - 0x88) 64 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l102477 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩,
       .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8,
       .mem (fr.rsp - 0x88) 64 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8)]
  | .l10247c => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .gpr 13 fr.r9, .reg 39 ⟨32, fr.mxcsr⟩,
       .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8,
       .mem (fr.rsp - 0x88) 64 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l102484 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .gpr 5 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩,
       .reg 50 ⟨16, fr.ftw⟩, .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8,
       .mem (fr.rsp - 0x88) 64 fr.rdx, .mem (fr.rsp - 0x30) 64 fr.rbx,
       .mem (fr.rsp - 0x28) 64 fr.r12, .mem (fr.rsp - 0x20) 64 fr.r13,
       .mem (fr.rsp - 0x18) 64 fr.r14, .mem (fr.rsp - 0x10) 64 fr.r15,
       .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0x950) 0x950,
       .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1024ab => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8, .mem (fr.rsp - 0x88) 64 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001230 8,
       .mem 0x31001230 64 0x30001230, .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1024c6 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8, .mem (fr.rsp - 0x88) 64 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001230 8,
       .mem 0x31001230 64 0x30001230, .fact (0x31001b88 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1024ed => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8, .mem (fr.rsp - 0x88) 64 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l1024ff => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x98) 64 fr.r8, .mem (fr.rsp - 0x88) 64 fr.rdx,
       .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l102501 => fun fr =>
      [.gpr 4 (fr.rsp - 0xd8), .reg 22 ⟨1, 0⟩, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0x950) 0x950, .fact (fr.low.toNat + 0x950 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | _ => fun _ => []

@[aes_refine_layout] def frameAt : Label → Refine.Activation → List Refine.Atom
  | .g1 l => frameAtG1 l
  | .g2 l => frameAtG2 l
  | _ => fun _ => []

section Contract

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {Ctx : Type}

end Contract

end Fn1022c0

end AesGcm.Proofs.Machine.LIR
