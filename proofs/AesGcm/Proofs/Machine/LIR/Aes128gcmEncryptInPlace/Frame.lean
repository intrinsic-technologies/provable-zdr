import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import AesGcm.Proofs.CFG.Refine.Contract
import AesGcm.Proofs.CFG.Refine.Lemma.SysVEntry

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

namespace Aes128gcmEncryptInPlace

def frameInfo : Refine.FrameInfo where
  entry := 0x30001380
  frameBytes := 0x1d8
  stackBytes := some 0xb20
  slots := [(3, 0x30), (5, 0x8), (12, 0x28), (13, 0x20), (14, 0x18), (15, 0x10)]
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 50, 51]
  clobbers := [0, 1, 2, 6, 7, 8, 9, 10, 11]
  callSlots := [(0x31001208, 0x30003f00), (0x31001210, 0x30003880), (0x31001228, 0x30003eb0), (0x31001230, 0x30001230)]

@[aes_refine_layout] def frameAtG0 : Label.G0 → Refine.Activation → List Refine.Atom
  | .l101380 => fun fr =>
      [.gpr 4 fr.rsp, .reg 22 ⟨1, 0⟩, .gpr 1 fr.rcx, .gpr 2 fr.rdx, .gpr 3 fr.rbx, .gpr 5 fr.rbp,
       .gpr 6 fr.rsi, .gpr 7 fr.rdi, .gpr 8 fr.r8, .gpr 9 fr.r9, .gpr 12 fr.r12, .gpr 13 fr.r13,
       .gpr 14 fr.r14, .gpr 15 fr.r15, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .readable fr.rsp 8, .mem fr.rsp 64 fr.ret,
       .fact (fr.ret.toNat < 2 ^ (32 : Nat)), .writable (fr.rsp - 0xb20) 0xb20,
       .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat), .fact (fr.rsp.toNat % 16 = 8),
       .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00, .readable 0x31001210 8,
       .mem 0x31001210 64 0x30003880, .readable 0x31001228 8, .mem 0x31001228 64 0x30003eb0,
       .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001d58 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1013b0 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001228 8,
       .mem 0x31001228 64 0x30003eb0, .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001d58 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l1013c8 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8), .readable 0x31001208 8, .mem 0x31001208 64 0x30003f00,
       .readable 0x31001210 8, .mem 0x31001210 64 0x30003880, .readable 0x31001228 8,
       .mem 0x31001228 64 0x30003eb0, .readable 0x31001230 8, .mem 0x31001230 64 0x30001230,
       .fact (0x31001d58 ≤ fr.rsp.toNat ∨ fr.rsp.toNat ≤ 0x31001208)]
  | .l101409 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l101410 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l101417 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l101444 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | .l101459 => fun fr =>
      [.gpr 4 (fr.rsp - 0x1d8), .reg 22 ⟨1, 0⟩, .gpr 3 fr.r9, .gpr 12 fr.rdx, .gpr 13 fr.rsi,
       .gpr 14 fr.r8, .gpr 15 fr.rcx, .reg 39 ⟨32, fr.mxcsr⟩, .reg 50 ⟨16, fr.ftw⟩,
       .reg 51 ⟨16, fr.fcw⟩, .mem (fr.rsp - 0x30) 64 fr.rbx, .mem (fr.rsp - 0x28) 64 fr.r12,
       .mem (fr.rsp - 0x20) 64 fr.r13, .mem (fr.rsp - 0x18) 64 fr.r14,
       .mem (fr.rsp - 0x10) 64 fr.r15, .mem (fr.rsp - 0x8) 64 fr.rbp, .readable fr.rsp 8,
       .mem fr.rsp 64 fr.ret, .fact (fr.ret.toNat < 2 ^ (32 : Nat)),
       .writable (fr.rsp - 0xb20) 0xb20, .fact (fr.low.toNat + 0xb20 ≤ fr.rsp.toNat),
       .fact (fr.rsp.toNat % 16 = 8)]
  | _ => fun _ => []

@[aes_refine_layout] def frameAt : Label → Refine.Activation → List Refine.Atom
  | .g0 l => frameAtG0 l
  | _ => fun _ => []

theorem callSlots_loaded {sections : Prelude.ImageSections}
    (hs : rodataSection ∈ sections) {mem : Ram}
    (h : ∀ x ∈ sections.toCodeMap, mem[x.1]? = some x.2) :
    ∀ c ∈ frameInfo.callSlots, Refine.Readable mem c.1 8 ∧ memLoad mem c.1 64 = c.2 :=
  Refine.FrameInfo.callSlots_of_section hs (by decide +kernel) h

theorem callSlots_span {sections : Prelude.ImageSections}
    (hs : rodataSection ∈ sections) :
    ∀ a : BitVec 64, Refine.FrameInfo.slotsLow frameInfo.callSlots ≤ a.toNat →
      a.toNat < Refine.FrameInfo.slotsHigh frameInfo.callSlots →
        ∃ b, (a, b) ∈ sections.toCodeMap :=
  Refine.FrameInfo.callSlotSpan_of_section hs (by decide +kernel)

section Contract

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {Ctx : Type}

end Contract

end Aes128gcmEncryptInPlace

end AesGcm.Proofs.Machine.LIR
