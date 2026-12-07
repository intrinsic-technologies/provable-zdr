/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addps
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Divps
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movhps
import X86Proofs.Lift.Generated.Footprints.Movlps
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulps
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shufps
import X86Proofs.Lift.Generated.Footprints.Sqrtss
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Unpckhps
import X86Proofs.Lift.Generated.Footprints.Unpcklps
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.forward

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x89, 0xFB, 0x48, 0x81, 0xEC,
    0x38, 0x01, 0x00, 0x00, 0x8B, 0x07, 0x8B, 0x4B, 0x0C, 0x4C, 0x8B, 0xB7, 0x88, 0x00, 0x00, 0x00,
    0x48, 0x89, 0x7C, 0x24, 0x38, 0x8B, 0x7F, 0x10, 0x41, 0x89, 0xC0, 0x89, 0x54, 0x24, 0x4C, 0x44,
    0x89, 0x44, 0x24, 0x5C, 0x0F, 0xAF, 0xC7, 0x99, 0xF7, 0xF9, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00,
    0x00, 0x89, 0xC8, 0x99, 0xF7, 0xFF, 0x49, 0x63, 0xF8, 0x48, 0x89, 0xBC, 0x24, 0xD8, 0x00, 0x00,
    0x00, 0x89, 0x84, 0x24, 0x8C, 0x00, 0x00, 0x00, 0x8B, 0x43, 0x04, 0x89, 0x84, 0x24, 0x10, 0x01,
    0x00, 0x00, 0x44, 0x89, 0xC0, 0x99, 0xF7, 0xF9, 0x48, 0x8B, 0x53, 0x28, 0x89, 0x44, 0x24, 0x08,
    0x48, 0x89, 0xF8, 0x48, 0xC1, 0xE7, 0x02, 0x0F, 0xAF, 0xC6, 0x48, 0x89, 0xBC, 0x24, 0xA8, 0x00,
    0x00, 0x00, 0x48, 0x98, 0x48, 0x8D, 0x34, 0x82, 0x48, 0x89, 0xFA, 0x4C, 0x89, 0xF7, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x8B, 0x73, 0x08, 0x44, 0x8B, 0x5C, 0x24, 0x08, 0x85, 0xF6, 0x0F, 0x8E, 0x97,
    0x15, 0x00, 0x00, 0x48, 0x63, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00, 0x8B, 0x5C, 0x24, 0x4C, 0x41,
    0x8D, 0x4B, 0xFF, 0x48, 0x8B, 0x7C, 0x24, 0x38, 0x8B, 0x54, 0x24, 0x5C, 0x89, 0x4C, 0x24, 0x28,
    0x89, 0xE8, 0x41, 0x89, 0xDD, 0x0F, 0xAF, 0xC3, 0x41, 0x8D, 0x5D, 0x01, 0x4C, 0x8B, 0x67, 0x30,
    0x89, 0x5C, 0x24, 0x58, 0x44, 0x8D, 0x4A, 0xFF, 0x48, 0x8B, 0x9F, 0x90, 0x00, 0x00, 0x00, 0x48,
    0x98, 0x48, 0x89, 0x84, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x04, 0xAD, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x89, 0x44, 0x24, 0x30, 0x49, 0x63, 0xC3, 0x48, 0x89, 0x44, 0x24, 0x78, 0x48, 0xC1,
    0xE0, 0x02, 0x48, 0x89, 0x84, 0x24, 0xF0, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xE8, 0x48, 0x98, 0x48,
    0xC1, 0xE0, 0x02, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x63, 0x84, 0x24, 0x10,
    0x01, 0x00, 0x00, 0x48, 0xC1, 0xE0, 0x02, 0x48, 0x89, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00, 0x85,
    0xD2, 0x0F, 0x8E, 0x3D, 0x15, 0x00, 0x00, 0x48, 0x8D, 0x87, 0xB0, 0x00, 0x00, 0x00, 0x66, 0x0F,
    0xEF, 0xDB, 0x45, 0x31, 0xC0, 0x48, 0xC7, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x89, 0x44, 0x24, 0x70, 0x48, 0x8D, 0x87, 0xC0, 0x00, 0x00, 0x00, 0x45, 0x31, 0xD2,
    0xF3, 0x0F, 0x2A, 0xDA, 0xC7, 0x44, 0x24, 0x2C, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24,
    0xE0, 0x00, 0x00, 0x00, 0x41, 0x83, 0xF9, 0x02, 0x0F, 0x86, 0x1C, 0x0F, 0x00, 0x00, 0x8B, 0x54,
    0x24, 0x5C, 0x4C, 0x89, 0xF0, 0x66, 0x0F, 0xEF, 0xC9, 0xC1, 0xEA, 0x02, 0x48, 0xC1, 0xE2, 0x04,
    0x4C, 0x01, 0xF2, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66,
    0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x0F, 0x10, 0x00, 0x48, 0x83, 0xC0, 0x10, 0x0F, 0x59, 0xC0, 0xF3, 0x0F, 0x58, 0xC8, 0x0F, 0x28,
    0xD0, 0x0F, 0xC6, 0xD0, 0x55, 0xF3, 0x0F, 0x58, 0xCA, 0x0F, 0x28, 0xD0, 0x0F, 0x15, 0xD0, 0x0F,
    0xC6, 0xC0, 0xFF, 0xF3, 0x0F, 0x58, 0xCA, 0xF3, 0x0F, 0x58, 0xC8, 0x48, 0x39, 0xD0, 0x75, 0xD0,
    0x8B, 0x44, 0x24, 0x5C, 0x89, 0xC2, 0x83, 0xE2, 0xFC, 0xA8, 0x03, 0x74, 0x49, 0x48, 0x63, 0xC2,
    0x8B, 0x7C, 0x24, 0x5C, 0xF3, 0x41, 0x0F, 0x10, 0x04, 0x86, 0x48, 0x8D, 0x0C, 0x85, 0x00, 0x00,
    0x00, 0x00, 0x8D, 0x42, 0x01, 0xF3, 0x0F, 0x59, 0xC0, 0xF3, 0x0F, 0x58, 0xC8, 0x39, 0xC7, 0x7E,
    0x25, 0xF3, 0x41, 0x0F, 0x10, 0x44, 0x0E, 0x04, 0x8D, 0x42, 0x02, 0xF3, 0x0F, 0x59, 0xC0, 0xF3,
    0x0F, 0x58, 0xC8, 0x39, 0xC7, 0x7E, 0x0F, 0xF3, 0x41, 0x0F, 0x10, 0x44, 0x0E, 0x08, 0xF3, 0x0F,
    0x59, 0xC0, 0xF3, 0x0F, 0x58, 0xC8, 0xF3, 0x0F, 0x5E, 0xCB, 0xF3, 0x0F, 0x10, 0x05, 0x00, 0x00,
    0x00, 0x00, 0xF3, 0x0F, 0x58, 0xC1, 0x66, 0x0F, 0xEF, 0xC9, 0x0F, 0x2E, 0xC8, 0x0F, 0x87, 0x5B,
    0x14, 0x00, 0x00, 0xF3, 0x0F, 0x51, 0xC0, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0xF3,
    0x0F, 0x5E, 0xD0, 0x8B, 0x7C, 0x24, 0x5C, 0x83, 0xFF, 0x01, 0x0F, 0x84, 0x75, 0x10, 0x00, 0x00,
    0x4B, 0x8D, 0x54, 0x14, 0x04, 0x48, 0x89, 0xD8, 0x48, 0x29, 0xD0, 0x48, 0x83, 0xF8, 0x08, 0x0F,
    0x86, 0x60, 0x10, 0x00, 0x00, 0x49, 0x8D, 0x56, 0x04, 0x48, 0x89, 0xD8, 0x48, 0x29, 0xD0, 0x48,
    0x83, 0xF8, 0x08, 0x0F, 0x86, 0x4C, 0x10, 0x00, 0x00, 0x41, 0x83, 0xF9, 0x02, 0x0F, 0x86, 0xE9,
    0x12, 0x00, 0x00, 0xC1, 0xEF, 0x02, 0x0F, 0x28, 0xCA, 0x4B, 0x8D, 0x0C, 0x14, 0x31, 0xC0, 0x89,
    0xFA, 0x0F, 0xC6, 0xC9, 0x00, 0x48, 0xC1, 0xE2, 0x04, 0x41, 0x0F, 0x10, 0x04, 0x06, 0x0F, 0x10,
    0x24, 0x01, 0x0F, 0x59, 0xC1, 0x0F, 0x59, 0xC4, 0x0F, 0x11, 0x04, 0x03, 0x48, 0x83, 0xC0, 0x10,
    0x48, 0x39, 0xD0, 0x75, 0xE4, 0x8B, 0x7C, 0x24, 0x5C, 0x89, 0xFE, 0x83, 0xE6, 0xFC, 0x89, 0xF0,
    0x39, 0xFE, 0x74, 0x54, 0x29, 0xF7, 0x83, 0xFF, 0x01, 0x74, 0x3A, 0xF3, 0x41, 0x0F, 0x7E, 0x0C,
    0x86, 0x0F, 0x28, 0xC2, 0x49, 0x8D, 0x14, 0x00, 0x0F, 0xC6, 0xC0, 0xE0, 0xF3, 0x0F, 0x7E, 0xC0,
    0x0F, 0x59, 0xC8, 0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x94, 0xF3, 0x0F, 0x7E, 0xC9, 0x0F, 0x59, 0xC1,
    0x0F, 0x13, 0x04, 0x83, 0x40, 0xF6, 0xC7, 0x01, 0x74, 0x1E, 0x89, 0xF8, 0x4B, 0x8D, 0x0C, 0x14,
    0x83, 0xE0, 0xFE, 0x01, 0xC6, 0x48, 0x63, 0xC6, 0xF3, 0x41, 0x0F, 0x59, 0x14, 0x86, 0xF3, 0x0F,
    0x59, 0x14, 0x81, 0xF3, 0x0F, 0x11, 0x14, 0x83, 0x49, 0x8D, 0x45, 0x01, 0x48, 0x89, 0x6C, 0x24,
    0x10, 0x44, 0x8B, 0x64, 0x24, 0x5C, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x8B, 0x44,
    0x24, 0x58, 0x4C, 0x89, 0x94, 0x24, 0xC8, 0x00, 0x00, 0x00, 0xC1, 0xE8, 0x02, 0x4C, 0x89, 0x84,
    0x24, 0xB8, 0x00, 0x00, 0x00, 0x48, 0xC1, 0xE0, 0x04, 0x4C, 0x89, 0xAC, 0x24, 0x00, 0x01, 0x00,
    0x00, 0x48, 0x89, 0x84, 0x24, 0xA0, 0x00, 0x00, 0x00, 0x44, 0x89, 0x8C, 0x24, 0xC0, 0x00, 0x00,
    0x00, 0x45, 0x89, 0xD9, 0xF3, 0x0F, 0x11, 0x9C, 0x24, 0xC4, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x6C,
    0x24, 0x70, 0x48, 0x89, 0xDE, 0x44, 0x89, 0xE2, 0x44, 0x89, 0x4C, 0x24, 0x08, 0x48, 0x89, 0xEF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x6C, 0x24, 0x38, 0x48, 0x89, 0xEE, 0x45, 0x89, 0xE0,
    0x4C, 0x8B, 0xBC, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x44, 0x89, 0xE1, 0x48, 0x89, 0x6C, 0x24, 0x70,
    0x49, 0x8B, 0x9D, 0xD0, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x55, 0x40, 0x49, 0xC1, 0xE7, 0x04, 0x4C,
    0x01, 0xFA, 0x48, 0x89, 0xDF, 0x4C, 0x89, 0xBC, 0x24, 0xD0, 0x00, 0x00, 0x00, 0xE8]

noncomputable def bytes1 : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0xAD, 0xD8, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x55, 0x48, 0x44,
    0x89, 0xE1, 0x44, 0x8B, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x70, 0x4C,
    0x01, 0xFA, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4D, 0x03, 0x7D, 0x50, 0x48, 0x8B,
    0x74, 0x24, 0x70, 0x44, 0x89, 0xE1, 0x49, 0x8B, 0xBD, 0xE0, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x84,
    0x24, 0x88, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xFA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x45, 0x85, 0xE4,
    0x44, 0x8B, 0x4C, 0x24, 0x08, 0x0F, 0x8E, 0x5C, 0x01, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xE4, 0xF3,
    0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x74, 0x24, 0x40, 0x45, 0x31, 0xED, 0xF3,
    0x41, 0x0F, 0x2A, 0xE1, 0x49, 0x89, 0xDE, 0x4C, 0x8D, 0xBC, 0x24, 0x28, 0x01, 0x00, 0x00, 0x44,
    0x89, 0xCB, 0xF3, 0x0F, 0x11, 0x54, 0x24, 0x20, 0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08, 0x66, 0x0F,
    0xEF, 0xE4, 0xF3, 0x0F, 0x2A, 0x64, 0x24, 0x4C, 0xF3, 0x0F, 0x11, 0x64, 0x24, 0x18, 0x0F, 0x1F,
    0x40, 0x00, 0x44, 0x89, 0xE8, 0xF3, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF,
    0xC9, 0x99, 0xF7, 0xFB, 0xF3, 0x0F, 0x2A, 0xCA, 0xF3, 0x0F, 0x5E, 0x4C, 0x24, 0x08, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xFE, 0x48, 0x8D, 0xBC, 0x24, 0x2C, 0x01, 0x00, 0x00, 0x0F, 0x28,
    0xC8, 0xF3, 0x0F, 0x10, 0x44, 0x24, 0x20, 0xF3, 0x0F, 0x5E, 0xC1, 0xF3, 0x0F, 0x59, 0x44, 0x24,
    0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0xAC, 0x24, 0x28, 0x01, 0x00, 0x00, 0xF3,
    0x0F, 0x10, 0xA4, 0x24, 0x2C, 0x01, 0x00, 0x00, 0x44, 0x39, 0xAC, 0x24, 0x88, 0x00, 0x00, 0x00,
    0x7F, 0x38, 0xF3, 0x43, 0x0F, 0x10, 0x34, 0xAE, 0xF3, 0x43, 0x0F, 0x10, 0x4C, 0xAE, 0x04, 0x0F,
    0x28, 0xC5, 0x0F, 0x28, 0xFC, 0xF3, 0x0F, 0x59, 0xC6, 0xF3, 0x0F, 0x59, 0xF9, 0xF3, 0x0F, 0x59,
    0xE6, 0xF3, 0x0F, 0x59, 0xE9, 0xF3, 0x0F, 0x5C, 0xC7, 0xF3, 0x0F, 0x58, 0xE5, 0x0F, 0x14, 0xC4,
    0x43, 0x0F, 0x13, 0x04, 0xAE, 0xEB, 0x6B, 0x0F, 0x1F, 0x00, 0xF3, 0x43, 0x0F, 0x10, 0x04, 0xAE,
    0xF3, 0x43, 0x0F, 0x10, 0x74, 0xAE, 0x04, 0x0F, 0x28, 0xCD, 0x0F, 0x28, 0xFC, 0xF3, 0x0F, 0x59,
    0xFE, 0xF3, 0x0F, 0x59, 0xC8, 0xF3, 0x0F, 0x59, 0xF5, 0xF3, 0x0F, 0x59, 0xC4, 0xF3, 0x0F, 0x5C,
    0xCF, 0x0F, 0x28, 0xFC, 0xF3, 0x0F, 0x58, 0xC6, 0x0F, 0x14, 0xC8, 0x43, 0x0F, 0x13, 0x0C, 0xAE,
    0xF3, 0x42, 0x0F, 0x10, 0x44, 0xAD, 0x00, 0xF3, 0x42, 0x0F, 0x10, 0x74, 0xAD, 0x04, 0x0F, 0x28,
    0xCD, 0xF3, 0x0F, 0x59, 0xC8, 0xF3, 0x0F, 0x59, 0xFE, 0xF3, 0x0F, 0x59, 0xC4, 0xF3, 0x0F, 0x59,
    0xF5, 0xF3, 0x0F, 0x5C, 0xCF, 0xF3, 0x0F, 0x58, 0xC6, 0x0F, 0x14, 0xC8, 0x42, 0x0F, 0x13, 0x4C,
    0xAD, 0x00, 0x49, 0x83, 0xC5, 0x02, 0x45, 0x39, 0xEC, 0x0F, 0x8F, 0xF3, 0xFE, 0xFF, 0xFF, 0x4C,
    0x8B, 0x74, 0x24, 0x40, 0x41, 0x89, 0xD9, 0x4C, 0x8B, 0x7C, 0x24, 0x38, 0x8B, 0x44, 0x24, 0x2C,
    0x48, 0x89, 0xEE, 0x44, 0x89, 0x4C, 0x24, 0x08, 0x8B, 0xBC, 0x24, 0x88, 0x00, 0x00, 0x00, 0x4C,
    0x8B, 0x6C, 0x24, 0x30, 0x41, 0x0F, 0xAF, 0x47, 0x18, 0x49, 0x8B, 0x9F, 0x00, 0x01, 0x00, 0x00,
    0x4C, 0x89, 0xEA, 0x0F, 0xAF, 0xC7, 0x48, 0x8B, 0xBC, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x48, 0x98,
    0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x01, 0xF8, 0x48, 0xC1, 0xE0, 0x02, 0x48,
    0x01, 0xC3, 0x49, 0x03, 0x87, 0xF8, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x49, 0x8B, 0xB7, 0xE0, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEA, 0x48, 0x89, 0xDF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x44, 0x8B, 0x4C, 0x24, 0x08, 0x41, 0x8B, 0x57, 0x0C, 0x45, 0x31, 0xC0, 0xC7,
    0x44, 0x24, 0x48, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x5C, 0x24, 0x38, 0x44, 0x89, 0xC8, 0xC1,
    0xE8, 0x02, 0x89, 0x44, 0x24, 0x2C, 0x85, 0xD2, 0x0F, 0x8E, 0x19, 0x05, 0x00, 0x00, 0x44, 0x89,
    0xA4, 0x24, 0x14, 0x01, 0x00, 0x00, 0x44, 0x89, 0xCB, 0x4C, 0x8B, 0x8C, 0x24, 0xF0, 0x00, 0x00,
    0x00, 0x4C, 0x89, 0xB4, 0x24, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x89, 0xC6, 0x66, 0x0F, 0x1F, 0x44,
    0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x38, 0x8B, 0x54, 0x24, 0x48, 0x8B, 0x47, 0x18, 0x48, 0x8B,
    0x8F, 0xE8, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0xBF, 0xD0, 0x00, 0x00, 0x00, 0x0F, 0xAF, 0xC2, 0x48,
    0x89, 0x4C, 0x24, 0x60, 0x48, 0x98, 0x48, 0x8D, 0x0C, 0x81, 0x48, 0x89, 0x44, 0x24, 0x68, 0x4A,
    0x8D, 0x04, 0xB5, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x20, 0x8B, 0x44, 0x24, 0x4C,
    0x48, 0x89, 0x4C, 0x24, 0x40, 0x85, 0xC0, 0x0F, 0x88, 0xF6, 0x09, 0x00, 0x00, 0x89, 0xD0, 0x66,
    0x0F, 0xEF, 0xD2, 0x4C, 0x8B, 0x9F, 0xF8, 0x00, 0x00, 0x00, 0x48, 0x89, 0xCD, 0x99, 0xF3, 0x0F,
    0x2A, 0xD3, 0x49, 0x89, 0xCA, 0xF7, 0xBC, 0x24, 0x8C, 0x00, 0x00, 0x00, 0x0F, 0xAF, 0xC3, 0x4C,
    0x63, 0xE0, 0x48, 0x8B, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC4, 0x48, 0x8B, 0x84,
    0x24, 0x90, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x2C, 0x81, 0x85, 0xDB, 0x0F, 0x8E, 0xDA, 0x09, 0x00,
    0x00, 0x4C, 0x89, 0xE7, 0x83, 0x7C, 0x24, 0x28, 0x02, 0x0F, 0x86, 0x1F, 0x01, 0x00, 0x00, 0x0F,
    0x1F, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x8B, 0x54, 0x24, 0x2C, 0x49, 0x8D, 0x0C, 0xBB, 0x66,
    0x0F, 0xEF, 0xC9, 0x49, 0x8D, 0x34, 0x07, 0x48, 0xC1, 0xE2, 0x04, 0x31, 0xC0, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F,
    0x40, 0x00, 0x0F, 0x10, 0x04, 0x06, 0x0F, 0x10, 0x2C, 0x01, 0x48, 0x83, 0xC0, 0x10, 0x0F, 0x59,
    0xC5, 0xF3, 0x0F, 0x58, 0xC8, 0x0F, 0x28, 0xD8, 0x0F, 0x28, 0xF8, 0x0F, 0xC6, 0xD8, 0x55, 0x0F,
    0x15, 0xF8, 0x0F, 0xC6, 0xC0, 0xFF, 0xF3, 0x0F, 0x58, 0xCB, 0xF3, 0x0F, 0x58, 0xCF, 0xF3, 0x0F,
    0x58, 0xC8, 0x48, 0x39, 0xC2, 0x75, 0xCB, 0x89, 0xD8, 0x83, 0xE0, 0xFC, 0xF6, 0xC3, 0x03, 0x74,
    0x5B, 0x48, 0x63, 0xD0, 0x48, 0x8D, 0x0C, 0x17, 0x4C, 0x01, 0xF2, 0xF3, 0x41, 0x0F, 0x10, 0x04,
    0x8B, 0xF3, 0x41, 0x0F, 0x59, 0x04, 0x97, 0x8D, 0x50, 0x01, 0xF3, 0x0F, 0x58, 0xC8, 0x39, 0xD3,
    0x7E, 0x3A, 0x48, 0x63, 0xD2, 0x83, 0xC0, 0x02, 0x49, 0x8D, 0x0C, 0x16, 0x48, 0x01, 0xFA, 0xF3,
    0x41, 0x0F, 0x10, 0x04, 0x8F, 0xF3, 0x41, 0x0F, 0x59, 0x04, 0x93, 0xF3, 0x0F, 0x58, 0xC8, 0x39,
    0xC3, 0x7E, 0x19, 0x48, 0x98, 0x4A, 0x8D, 0x14, 0x30, 0x48, 0x01, 0xF8, 0xF3, 0x41, 0x0F, 0x10,
    0x04, 0x97, 0xF3, 0x41, 0x0F, 0x59, 0x04, 0x83, 0xF3, 0x0F, 0x58, 0xC8, 0x66, 0x0F, 0xEF, 0xC0,
    0x0F, 0x2E, 0xC2, 0x0F, 0x87, 0xF6, 0x08, 0x00, 0x00, 0x0F, 0x28, 0xC2, 0xF3, 0x0F, 0x51, 0xC0]

noncomputable def bytes2 : List UInt8 :=
  [0xF3, 0x0F, 0x5E, 0xC8, 0x48, 0x8B, 0x44, 0x24, 0x10, 0x49, 0x83, 0xC2, 0x04, 0x48, 0x01, 0xC7,
    0xF3, 0x41, 0x0F, 0x11, 0x4A, 0xFC, 0x4D, 0x39, 0xEA, 0x74, 0x37, 0x66, 0x0F, 0xEF, 0xC9, 0x85,
    0xDB, 0x7E, 0xDD, 0x83, 0x7C, 0x24, 0x28, 0x02, 0x0F, 0x87, 0xE4, 0xFE, 0xFF, 0xFF, 0x31, 0xC0,
    0x66, 0x0F, 0xEF, 0xC9, 0xE9, 0x58, 0xFF, 0xFF, 0xFF, 0x4D, 0x89, 0xF1, 0x44, 0x89, 0xE3, 0x48,
    0x8B, 0x6C, 0x24, 0x18, 0x4C, 0x8B, 0x74, 0x24, 0x50, 0x4C, 0x8B, 0x64, 0x24, 0x08, 0x0F, 0x1F,
    0x40, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x40, 0x83, 0x7C, 0x24, 0x58, 0x01, 0xF3, 0x0F, 0x10, 0x08,
    0x7E, 0x25, 0x48, 0x8B, 0xBC, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x14, 0x38, 0x0F, 0x1F,
    0x40, 0x00, 0xF3, 0x0F, 0x10, 0x40, 0x04, 0x48, 0x83, 0xC0, 0x04, 0xF3, 0x0F, 0x5F, 0xC1, 0x0F,
    0x28, 0xC8, 0x48, 0x39, 0xC2, 0x75, 0xEB, 0x4C, 0x8B, 0x7C, 0x24, 0x40, 0x89, 0x5C, 0x24, 0x50,
    0x66, 0x0F, 0xEF, 0xD2, 0xF3, 0x0F, 0x11, 0x4C, 0x24, 0x18, 0x4C, 0x89, 0xFB, 0x4D, 0x89, 0xCF,
    0x66, 0x90, 0xF3, 0x0F, 0x10, 0x03, 0xF3, 0x0F, 0x5C, 0x44, 0x24, 0x18, 0xF3, 0x0F, 0x11, 0x54,
    0x24, 0x08, 0x48, 0x83, 0xC3, 0x04, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x54, 0x24,
    0x08, 0xF3, 0x0F, 0x11, 0x43, 0xFC, 0xF3, 0x0F, 0x58, 0xD0, 0x49, 0x39, 0xDD, 0x75, 0xD3, 0x83,
    0x7C, 0x24, 0x4C, 0x02, 0x8B, 0x5C, 0x24, 0x50, 0x4D, 0x89, 0xF9, 0x0F, 0x86, 0xB1, 0x08, 0x00,
    0x00, 0x48, 0x8B, 0x44, 0x24, 0x40, 0x48, 0x8B, 0xBC, 0x24, 0xA0, 0x00, 0x00, 0x00, 0x0F, 0x28,
    0xCA, 0x0F, 0xC6, 0xC9, 0x00, 0x48, 0x8D, 0x14, 0x38, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F,
    0x1F, 0x00, 0x0F, 0x10, 0x00, 0x48, 0x83, 0xC0, 0x10, 0x0F, 0x5E, 0xC1, 0x0F, 0x11, 0x40, 0xF0,
    0x48, 0x39, 0xD0, 0x75, 0xED, 0x8B, 0x7C, 0x24, 0x58, 0x89, 0xF8, 0x83, 0xE0, 0xFC, 0x83, 0xE7,
    0x03, 0x89, 0xC2, 0x74, 0x55, 0x8B, 0x4C, 0x24, 0x58, 0x29, 0xC1, 0x39, 0x44, 0x24, 0x4C, 0x74,
    0x31, 0x48, 0x8B, 0x7C, 0x24, 0x68, 0x0F, 0x28, 0xCA, 0x0F, 0xC6, 0xC9, 0xE0, 0x0F, 0x16, 0x0D,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x01, 0xF8, 0x48, 0x8B, 0x7C, 0x24, 0x60, 0xF3, 0x0F, 0x7E, 0x04,
    0x87, 0x0F, 0x5E, 0xC1, 0x0F, 0x13, 0x04, 0x87, 0xF6, 0xC1, 0x01, 0x74, 0x1D, 0x83, 0xE1, 0xFE,
    0x01, 0xCA, 0x48, 0x8B, 0x44, 0x24, 0x40, 0x48, 0x63, 0xD2, 0x48, 0x8D, 0x04, 0x90, 0xF3, 0x0F,
    0x10, 0x00, 0xF3, 0x0F, 0x5E, 0xC2, 0xF3, 0x0F, 0x11, 0x00, 0x4C, 0x8B, 0x7C, 0x24, 0x38, 0x48,
    0x8B, 0x4C, 0x24, 0x20, 0x4C, 0x89, 0xCA, 0x31, 0xF6, 0x4C, 0x89, 0x4C, 0x24, 0x08, 0x4D, 0x8B,
    0x87, 0x90, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xC1, 0x4C, 0x89, 0x44, 0x24, 0x18, 0x48, 0x89, 0xCF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xDB, 0x4C, 0x8B, 0x4C, 0x24, 0x08, 0x4D, 0x8B, 0x9F, 0x00,
    0x01, 0x00, 0x00, 0x48, 0x89, 0xC1, 0x0F, 0x8E, 0x66, 0x01, 0x00, 0x00, 0x8B, 0x54, 0x24, 0x2C,
    0x4C, 0x8B, 0x44, 0x24, 0x18, 0x4B, 0x8D, 0x04, 0xA3, 0x48, 0xC1, 0xE2, 0x04, 0xF3, 0x0F, 0x10,
    0x55, 0x00, 0x83, 0xFB, 0x01, 0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x78, 0x04, 0x48,
    0x89, 0xCE, 0x48, 0x29, 0xFE, 0x48, 0x83, 0xFE, 0x08, 0x0F, 0x86, 0xE9, 0x00, 0x00, 0x00, 0x83,
    0x7C, 0x24, 0x28, 0x02, 0x0F, 0x86, 0x9D, 0x06, 0x00, 0x00, 0x0F, 0x28, 0xCA, 0x31, 0xF6, 0x0F,
    0xC6, 0xC9, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x0F, 0x10, 0x04, 0x30, 0x0F, 0x10, 0x34, 0x31, 0x0F, 0x59, 0xC1, 0x0F, 0x58, 0xC6,
    0x0F, 0x11, 0x04, 0x31, 0x48, 0x83, 0xC6, 0x10, 0x48, 0x39, 0xD6, 0x75, 0xE5, 0x89, 0xDE, 0x83,
    0xE6, 0xFC, 0x89, 0xF7, 0x39, 0xDE, 0x74, 0x5E, 0x41, 0x89, 0xDA, 0x41, 0x29, 0xF2, 0x41, 0x83,
    0xFA, 0x01, 0x74, 0x3A, 0x4E, 0x8D, 0x3C, 0x37, 0x4C, 0x01, 0xE7, 0x0F, 0x28, 0xCA, 0xF3, 0x41,
    0x0F, 0x7E, 0x04, 0xBB, 0x0F, 0xC6, 0xC9, 0xE0, 0xF3, 0x0F, 0x7E, 0xC9, 0x0F, 0x59, 0xC1, 0xF3,
    0x43, 0x0F, 0x7E, 0x0C, 0xB8, 0xF3, 0x0F, 0x7E, 0xC0, 0x0F, 0x58, 0xC1, 0x43, 0x0F, 0x13, 0x04,
    0xB8, 0x41, 0xF6, 0xC2, 0x01, 0x74, 0x1F, 0x41, 0x83, 0xE2, 0xFE, 0x44, 0x01, 0xD6, 0x48, 0x63,
    0xF6, 0x48, 0x8D, 0x3C, 0xB1, 0x4C, 0x01, 0xE6, 0xF3, 0x41, 0x0F, 0x59, 0x14, 0xB3, 0xF3, 0x0F,
    0x58, 0x17, 0xF3, 0x0F, 0x11, 0x17, 0x48, 0x8B, 0x7C, 0x24, 0x10, 0x48, 0x83, 0xC5, 0x04, 0x49,
    0x01, 0xFC, 0x48, 0x8B, 0x7C, 0x24, 0x30, 0x48, 0x01, 0xF8, 0x49, 0x39, 0xED, 0x74, 0x63, 0x48,
    0x8D, 0x78, 0x04, 0x48, 0x89, 0xCE, 0xF3, 0x0F, 0x10, 0x55, 0x00, 0x48, 0x29, 0xFE, 0x48, 0x83,
    0xFE, 0x08, 0x0F, 0x87, 0x17, 0xFF, 0xFF, 0xFF, 0x31, 0xF6, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xF3, 0x0F, 0x10, 0x04, 0x30, 0xF3, 0x0F, 0x59, 0xC2, 0xF3, 0x0F, 0x58, 0x04, 0x31,
    0xF3, 0x0F, 0x11, 0x04, 0x31, 0x48, 0x83, 0xC6, 0x04, 0x49, 0x39, 0xF1, 0x75, 0xE4, 0x48, 0x8B,
    0x7C, 0x24, 0x10, 0x48, 0x83, 0xC5, 0x04, 0x49, 0x01, 0xFC, 0x48, 0x8B, 0x7C, 0x24, 0x30, 0x48,
    0x01, 0xF8, 0x49, 0x39, 0xED, 0x0F, 0x85, 0xB2, 0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x80, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x78, 0x83, 0x44, 0x24, 0x48, 0x01, 0x8B, 0x44, 0x24, 0x48,
    0x49, 0x01, 0xFE, 0x48, 0x8B, 0x7C, 0x24, 0x38, 0x39, 0x47, 0x0C, 0x0F, 0x8F, 0x21, 0xFB, 0xFF,
    0xFF, 0x4C, 0x8B, 0xB4, 0x24, 0x08, 0x01, 0x00, 0x00, 0x44, 0x8B, 0xA4, 0x24, 0x14, 0x01, 0x00,
    0x00, 0x41, 0x89, 0xD9, 0x48, 0x89, 0xFB, 0x4C, 0x8B, 0x7C, 0x24, 0x70, 0x48, 0x8B, 0xB3, 0x90,
    0x00, 0x00, 0x00, 0x44, 0x89, 0xE2, 0x44, 0x89, 0x4C, 0x24, 0x08, 0x4C, 0x89, 0xFF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x89, 0xD8, 0x45, 0x89, 0xE0, 0x44, 0x89, 0xE1, 0x48, 0x8B, 0x9B, 0x98,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x94, 0x24, 0xD0, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xFE, 0x48, 0x03,
    0x50, 0x58, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x45, 0x85, 0xE4, 0x44, 0x8B, 0x4C,
    0x24, 0x08, 0x0F, 0x8E, 0x7C, 0x07, 0x00, 0x00, 0x41, 0x83, 0xFC, 0x01, 0x0F, 0x84, 0xFB, 0x06,
    0x00, 0x00, 0x48, 0x8D, 0x53, 0x04, 0x4C, 0x89, 0xF0, 0x48, 0x29, 0xD0, 0x48, 0x83, 0xF8, 0x08,
    0x0F, 0x86, 0xE7, 0x06, 0x00, 0x00, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02, 0x44, 0x89,
    0xE2, 0x0F, 0x86, 0xB3, 0x09, 0x00, 0x00, 0xC1, 0xEA, 0x02, 0x31, 0xC0, 0x48, 0xC1, 0xE2, 0x04,
    0x41, 0x0F, 0x10, 0x04, 0x06, 0x0F, 0x10, 0x24, 0x03, 0x0F, 0x58, 0xC4, 0x41, 0x0F, 0x11, 0x04]

noncomputable def bytes3 : List UInt8 :=
  [0x06, 0x48, 0x83, 0xC0, 0x10, 0x48, 0x39, 0xD0, 0x75, 0xE6, 0x44, 0x89, 0xE0, 0x83, 0xE0, 0xFC,
    0x89, 0xC1, 0x44, 0x39, 0xE0, 0x0F, 0x84, 0x8D, 0x06, 0x00, 0x00, 0x44, 0x89, 0xE2, 0x29, 0xC2,
    0x83, 0xFA, 0x01, 0x74, 0x1D, 0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x8E, 0xF3, 0x0F, 0x7E, 0x04, 0x8B,
    0x0F, 0x58, 0xC1, 0x41, 0x0F, 0x13, 0x04, 0x8E, 0xF6, 0xC2, 0x01, 0x74, 0x18, 0x83, 0xE2, 0xFE,
    0x01, 0xD0, 0x48, 0x98, 0x49, 0x8D, 0x14, 0x86, 0xF3, 0x0F, 0x10, 0x02, 0xF3, 0x0F, 0x58, 0x04,
    0x83, 0xF3, 0x0F, 0x11, 0x02, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00,
    0x00, 0x02, 0x48, 0x8B, 0x68, 0x38, 0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00, 0x0F, 0x86, 0x0D,
    0x09, 0x00, 0x00, 0x44, 0x89, 0xE2, 0x4C, 0x89, 0xF0, 0x66, 0x0F, 0xEF, 0xC9, 0xC1, 0xEA, 0x02,
    0x48, 0xC1, 0xE2, 0x04, 0x4C, 0x01, 0xF2, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x0F, 0x10, 0x00, 0x48, 0x83, 0xC0, 0x10, 0x0F, 0x59, 0xC0, 0xF3, 0x0F, 0x58, 0xC8,
    0x0F, 0x28, 0xD0, 0x0F, 0xC6, 0xD0, 0x55, 0xF3, 0x0F, 0x58, 0xCA, 0x0F, 0x28, 0xD0, 0x0F, 0x15,
    0xD0, 0x0F, 0xC6, 0xC0, 0xFF, 0xF3, 0x0F, 0x58, 0xCA, 0xF3, 0x0F, 0x58, 0xC8, 0x48, 0x39, 0xD0,
    0x75, 0xD0, 0x44, 0x89, 0xE0, 0x83, 0xE0, 0xFC, 0x41, 0xF6, 0xC4, 0x03, 0x0F, 0x84, 0x68, 0x05,
    0x00, 0x00, 0x48, 0x63, 0xC8, 0xF3, 0x41, 0x0F, 0x10, 0x04, 0x8E, 0x48, 0x8D, 0x14, 0x8D, 0x00,
    0x00, 0x00, 0x00, 0x8D, 0x48, 0x01, 0xF3, 0x0F, 0x59, 0xC0, 0xF3, 0x0F, 0x58, 0xC1, 0x41, 0x39,
    0xCC, 0x0F, 0x8E, 0xA4, 0x04, 0x00, 0x00, 0xF3, 0x41, 0x0F, 0x10, 0x4C, 0x16, 0x04, 0x83, 0xC0,
    0x02, 0xF3, 0x0F, 0x59, 0xC9, 0xF3, 0x0F, 0x58, 0xC8, 0x41, 0x39, 0xC4, 0x0F, 0x8E, 0xF2, 0x04,
    0x00, 0x00, 0xF3, 0x41, 0x0F, 0x10, 0x44, 0x16, 0x08, 0xF3, 0x0F, 0x59, 0xC0, 0xF3, 0x0F, 0x58,
    0xC1, 0x66, 0x0F, 0xEF, 0xC9, 0xF3, 0x0F, 0x5E, 0x84, 0x24, 0xC4, 0x00, 0x00, 0x00, 0xF3, 0x0F,
    0x58, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x2E, 0xC8, 0x0F, 0x87, 0xE7, 0x04, 0x00, 0x00, 0xF3,
    0x0F, 0x51, 0xC0, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x5E, 0xD0, 0x48,
    0x8B, 0xBC, 0x24, 0xC8, 0x00, 0x00, 0x00, 0x48, 0x89, 0xD8, 0x48, 0x8D, 0x54, 0x3D, 0x04, 0x48,
    0x29, 0xD0, 0x48, 0x83, 0xF8, 0x08, 0x0F, 0x86, 0x63, 0x04, 0x00, 0x00, 0x49, 0x8D, 0x56, 0x04,
    0x48, 0x89, 0xD8, 0x48, 0x29, 0xD0, 0x48, 0x83, 0xF8, 0x08, 0x0F, 0x86, 0x4F, 0x04, 0x00, 0x00,
    0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02, 0x0F, 0x86, 0xE6, 0x07, 0x00, 0x00, 0x44, 0x89,
    0xE2, 0x0F, 0x28, 0xCA, 0x48, 0x8D, 0x4C, 0x3D, 0x00, 0x31, 0xC0, 0xC1, 0xEA, 0x02, 0x0F, 0xC6,
    0xC9, 0x00, 0x48, 0xC1, 0xE2, 0x04, 0x41, 0x0F, 0x10, 0x04, 0x06, 0x0F, 0x10, 0x24, 0x01, 0x0F,
    0x59, 0xC1, 0x0F, 0x59, 0xC4, 0x0F, 0x11, 0x04, 0x03, 0x48, 0x83, 0xC0, 0x10, 0x48, 0x39, 0xC2,
    0x75, 0xE4, 0x44, 0x89, 0xE0, 0x83, 0xE0, 0xFC, 0x89, 0xC1, 0x44, 0x39, 0xE0, 0x74, 0x64, 0x44,
    0x89, 0xE2, 0x29, 0xC2, 0x83, 0xFA, 0x01, 0x74, 0x3B, 0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x8E, 0x0F,
    0x28, 0xC2, 0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0xC6, 0xC0, 0xE0, 0xF3, 0x0F,
    0x7E, 0xC0, 0x0F, 0x59, 0xC8, 0x48, 0x8D, 0x34, 0x0F, 0xF3, 0x0F, 0x7E, 0x44, 0xB5, 0x00, 0xF3,
    0x0F, 0x7E, 0xC9, 0x0F, 0x59, 0xC1, 0x0F, 0x13, 0x04, 0x8B, 0xF6, 0xC2, 0x01, 0x74, 0x24, 0x83,
    0xE2, 0xFE, 0x01, 0xD0, 0x48, 0x98, 0x48, 0x8B, 0xBC, 0x24, 0xC8, 0x00, 0x00, 0x00, 0xF3, 0x41,
    0x0F, 0x59, 0x14, 0x86, 0x48, 0x8D, 0x54, 0x85, 0x00, 0xF3, 0x0F, 0x59, 0x14, 0x3A, 0xF3, 0x0F,
    0x11, 0x14, 0x83, 0x4C, 0x8B, 0x7C, 0x24, 0x70, 0x48, 0x89, 0xDE, 0x44, 0x89, 0xE2, 0x44, 0x89,
    0x4C, 0x24, 0x08, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x5C, 0x24, 0x38,
    0x4C, 0x89, 0xFE, 0x44, 0x89, 0xE1, 0x4C, 0x8B, 0xAC, 0x24, 0xD0, 0x00, 0x00, 0x00, 0x44, 0x8B,
    0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x4C, 0x89, 0x7C, 0x24, 0x70, 0x48, 0x8B, 0xAB, 0xA0, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x53, 0x60, 0x48, 0x89, 0xEF, 0x4C, 0x01, 0xEA, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x4C, 0x8B, 0xBB, 0xA8, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x53, 0x70, 0x44, 0x89, 0xE1, 0x8B,
    0x9C, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x70, 0x4C, 0x01, 0xEA, 0x4C, 0x89,
    0xFF, 0x41, 0x89, 0xD8, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xDB, 0x44, 0x8B, 0x4C, 0x24, 0x08,
    0x0F, 0x8E, 0x84, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x84, 0x24, 0xF8, 0x00, 0x00, 0x00, 0xF3, 0x0F,
    0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0xED, 0x48, 0x89, 0x6C, 0x24, 0x20, 0x48, 0x8D,
    0x5C, 0x05, 0x00, 0xF3, 0x0F, 0x11, 0x54, 0x24, 0x18, 0x4C, 0x89, 0xFD, 0x4D, 0x89, 0xEF, 0x45,
    0x89, 0xCD, 0xF3, 0x41, 0x0F, 0x10, 0x27, 0x49, 0x83, 0xC7, 0x04, 0x48, 0x83, 0xC5, 0x04, 0x0F,
    0x28, 0xC4, 0x0F, 0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x64, 0x24, 0x08, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x64, 0x24, 0x18, 0x0F, 0x28, 0xC8, 0xF3, 0x0F, 0x58,
    0xCC, 0xF3, 0x0F, 0x5E, 0xE1, 0x0F, 0x28, 0xC4, 0xF3, 0x0F, 0x10, 0x64, 0x24, 0x08, 0xF3, 0x0F,
    0x59, 0xC4, 0xF3, 0x0F, 0x59, 0x45, 0xFC, 0xF3, 0x41, 0x0F, 0x11, 0x47, 0xFC, 0x49, 0x39, 0xDF,
    0x75, 0xB0, 0x48, 0x8B, 0x6C, 0x24, 0x20, 0x45, 0x89, 0xE9, 0x44, 0x8B, 0xAC, 0x24, 0x10, 0x01,
    0x00, 0x00, 0x4C, 0x8B, 0xBC, 0x24, 0xE0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEE, 0x44, 0x89, 0x4C,
    0x24, 0x08, 0x44, 0x89, 0xEA, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44,
    0x24, 0x38, 0x45, 0x89, 0xE0, 0x44, 0x89, 0xE9, 0x48, 0x8B, 0x94, 0x24, 0xD0, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xFE, 0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00, 0x48, 0x03, 0x50, 0x68, 0x48, 0x89,
    0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x45, 0x85, 0xE4, 0x44, 0x8B, 0x4C, 0x24, 0x08, 0x0F, 0x8E,
    0x90, 0x05, 0x00, 0x00, 0x8B, 0x7C, 0x24, 0x5C, 0x45, 0x89, 0xCB, 0x48, 0x8B, 0x6C, 0x24, 0x10,
    0x4C, 0x8B, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0xAC, 0x24, 0x00, 0x01, 0x00, 0x00,
    0x44, 0x8B, 0x8C, 0x24, 0xC0, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x9C, 0x24, 0xC4, 0x00, 0x00,
    0x00, 0x83, 0xFF, 0x01, 0x0F, 0x84, 0xB8, 0x02, 0x00, 0x00, 0x48, 0x8D, 0x53, 0x04, 0x4C, 0x89,
    0xF0, 0x48, 0x29, 0xD0, 0x48, 0x83, 0xF8, 0x08, 0x0F, 0x86, 0xA4, 0x02, 0x00, 0x00, 0x41, 0x83,
    0xF9, 0x02, 0x0F, 0x86, 0xBB, 0x05, 0x00, 0x00, 0xC1, 0xEF, 0x02, 0x31, 0xC0, 0x89, 0xFA, 0x48,
    0xC1, 0xE2, 0x04, 0x0F, 0x10, 0x04, 0x03, 0x41, 0x0F, 0x10, 0x24, 0x06, 0x0F, 0x58, 0xC4, 0x41]

noncomputable def bytes4 : List UInt8 :=
  [0x0F, 0x11, 0x04, 0x06, 0x48, 0x83, 0xC0, 0x10, 0x48, 0x39, 0xC2, 0x75, 0xE6, 0x8B, 0x7C, 0x24,
    0x5C, 0x89, 0xFA, 0x83, 0xE2, 0xFC, 0x89, 0xD0, 0x39, 0xFA, 0x74, 0x3C, 0x29, 0xD7, 0x89, 0xF9,
    0x83, 0xFF, 0x01, 0x74, 0x1F, 0xF3, 0x41, 0x0F, 0x7E, 0x0C, 0x86, 0xF3, 0x0F, 0x7E, 0x04, 0x83,
    0x0F, 0x58, 0xC1, 0x41, 0x0F, 0x13, 0x04, 0x86, 0xF6, 0xC1, 0x01, 0x74, 0x1B, 0x89, 0xC8, 0x83,
    0xE0, 0xFE, 0x01, 0xC2, 0x48, 0x63, 0xC2, 0x49, 0x8D, 0x14, 0x86, 0xF3, 0x0F, 0x10, 0x02, 0xF3,
    0x0F, 0x58, 0x04, 0x83, 0xF3, 0x0F, 0x11, 0x02, 0x48, 0x8B, 0xBC, 0x24, 0xD8, 0x00, 0x00, 0x00,
    0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01, 0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00, 0x00,
    0x00, 0x49, 0x01, 0xF8, 0x48, 0x8B, 0x7C, 0x24, 0x38, 0x39, 0x47, 0x08, 0x0F, 0x8E, 0xC3, 0x02,
    0x00, 0x00, 0x89, 0x44, 0x24, 0x2C, 0x4C, 0x8B, 0x67, 0x30, 0x4E, 0x8D, 0x14, 0x85, 0x00, 0x00,
    0x00, 0x00, 0x41, 0x83, 0xF9, 0x02, 0x0F, 0x87, 0xE4, 0xF0, 0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xC9,
    0x31, 0xD2, 0xE9, 0x68, 0xF1, 0xFF, 0xFF, 0x41, 0x89, 0xDA, 0x31, 0xFF, 0x31, 0xF6, 0xE9, 0xB1,
    0xF9, 0xFF, 0xFF, 0x48, 0x89, 0xF8, 0x4C, 0x89, 0xCA, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x31, 0xF6,
    0x48, 0x03, 0xB8, 0x90, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x4C, 0x8B, 0x4C, 0x24, 0x08, 0xE9, 0x57, 0xFA, 0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xC0, 0x4C,
    0x89, 0xE7, 0x66, 0x0F, 0xEF, 0xC9, 0x0F, 0x2E, 0xC2, 0x0F, 0x86, 0x0A, 0xF7, 0xFF, 0xFF, 0x4C,
    0x89, 0x64, 0x24, 0x08, 0x41, 0x89, 0xDC, 0x4C, 0x89, 0xD3, 0x48, 0x89, 0x6C, 0x24, 0x18, 0x48,
    0x89, 0xFD, 0x4C, 0x89, 0x74, 0x24, 0x50, 0x4D, 0x89, 0xCE, 0x0F, 0x28, 0xC2, 0x48, 0x83, 0xC3,
    0x04, 0xF3, 0x0F, 0x11, 0x8C, 0x24, 0x1C, 0x01, 0x00, 0x00, 0x4C, 0x89, 0x9C, 0x24, 0x20, 0x01,
    0x00, 0x00, 0xF3, 0x0F, 0x11, 0x94, 0x24, 0x18, 0x01, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x44, 0x24, 0x10, 0xF3, 0x0F, 0x10, 0x8C, 0x24, 0x1C, 0x01, 0x00, 0x00, 0xF3, 0x0F,
    0x5E, 0xC8, 0x48, 0x01, 0xC5, 0xF3, 0x0F, 0x11, 0x4B, 0xFC, 0x4C, 0x39, 0xEB, 0x0F, 0x84, 0xE6,
    0xF6, 0xFF, 0xFF, 0x45, 0x85, 0xE4, 0x4C, 0x8B, 0x9C, 0x24, 0x20, 0x01, 0x00, 0x00, 0x66, 0x0F,
    0xEF, 0xC9, 0xF3, 0x0F, 0x10, 0x94, 0x24, 0x18, 0x01, 0x00, 0x00, 0x7E, 0x9D, 0x4D, 0x89, 0xF1,
    0x48, 0x89, 0xEF, 0x49, 0x89, 0xDA, 0x48, 0x8B, 0x6C, 0x24, 0x18, 0x44, 0x89, 0xE3, 0x4C, 0x8B,
    0x74, 0x24, 0x50, 0x4C, 0x8B, 0x64, 0x24, 0x08, 0xE9, 0x77, 0xF5, 0xFF, 0xFF, 0x0F, 0x1F, 0x44,
    0x00, 0x00, 0x31, 0xC0, 0x31, 0xD2, 0xE9, 0x9A, 0xF7, 0xFF, 0xFF, 0xF3, 0x0F, 0x5E, 0x84, 0x24,
    0xC4, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC9, 0xF3, 0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0x2E, 0xC8, 0x77, 0x71, 0xF3, 0x0F, 0x51, 0xC0, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00,
    0x00, 0xF3, 0x0F, 0x5E, 0xD0, 0x41, 0x83, 0xFC, 0x01, 0x0F, 0x85, 0x80, 0xFB, 0xFF, 0xFF, 0x48,
    0x8B, 0x84, 0x24, 0xC8, 0x00, 0x00, 0x00, 0x48, 0x01, 0xC5, 0x31, 0xC0, 0xF3, 0x41, 0x0F, 0x10,
    0x04, 0x06, 0xF3, 0x0F, 0x59, 0xC2, 0xF3, 0x0F, 0x59, 0x44, 0x05, 0x00, 0xF3, 0x0F, 0x11, 0x04,
    0x03, 0x48, 0x83, 0xC0, 0x04, 0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00, 0x75, 0xDD, 0xE9,
    0x2F, 0xFC, 0xFF, 0xFF, 0xF3, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x5E, 0x8C,
    0x24, 0xC4, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x58, 0xC1, 0x66, 0x0F, 0xEF, 0xC9, 0x0F, 0x2E, 0xC8,
    0x0F, 0x86, 0x19, 0xFB, 0xFF, 0xFF, 0x44, 0x89, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x44, 0x8B, 0x4C, 0x24, 0x08, 0xEB, 0x82, 0x0F, 0x1F, 0x00, 0xF3, 0x0F, 0x10, 0x05, 0x00, 0x00,
    0x00, 0x00, 0xF3, 0x0F, 0x5E, 0x8C, 0x24, 0xC4, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x58, 0xC1, 0x66,
    0x0F, 0xEF, 0xC9, 0x0F, 0x2E, 0xC8, 0x0F, 0x86, 0xE3, 0xFA, 0xFF, 0xFF, 0x44, 0x89, 0x4C, 0x24,
    0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8B,
    0x4C, 0x24, 0x08, 0xF3, 0x0F, 0x5E, 0xD0, 0xE9, 0xD3, 0xFA, 0xFF, 0xFF, 0x66, 0x0F, 0x1F, 0x44,
    0x00, 0x00, 0x31, 0xC0, 0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06, 0xF3, 0x0F, 0x58, 0x04, 0x03, 0xF3,
    0x41, 0x0F, 0x11, 0x04, 0x06, 0x48, 0x83, 0xC0, 0x04, 0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00,
    0x00, 0x75, 0xE1, 0xE9, 0xB0, 0xFD, 0xFF, 0xFF, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x48, 0x8B, 0x68,
    0x38, 0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00, 0xE9, 0xB6, 0xF9, 0xFF, 0xFF, 0x31, 0xC0, 0xF3,
    0x41, 0x0F, 0x10, 0x04, 0x06, 0xF3, 0x0F, 0x58, 0x04, 0x03, 0xF3, 0x41, 0x0F, 0x11, 0x04, 0x06,
    0x48, 0x83, 0xC0, 0x04, 0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00, 0x75, 0xE1, 0x48, 0x8B,
    0x44, 0x24, 0x38, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x02, 0x48, 0x8B, 0x68, 0x38, 0x48,
    0x8B, 0x98, 0x90, 0x00, 0x00, 0x00, 0x0F, 0x87, 0x77, 0xF9, 0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xC9,
    0x31, 0xC0, 0xE9, 0xCB, 0xF9, 0xFF, 0xFF, 0x4B, 0x8D, 0x14, 0x14, 0x31, 0xC0, 0xF3, 0x41, 0x0F,
    0x10, 0x04, 0x06, 0xF3, 0x0F, 0x59, 0xC2, 0xF3, 0x0F, 0x59, 0x04, 0x02, 0xF3, 0x0F, 0x11, 0x04,
    0x03, 0x48, 0x83, 0xC0, 0x04, 0x48, 0x39, 0x84, 0x24, 0xA8, 0x00, 0x00, 0x00, 0x75, 0xDE, 0xE9,
    0x26, 0xF0, 0xFF, 0xFF, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x48, 0x8B, 0x98, 0x90, 0x00, 0x00, 0x00,
    0xE9, 0xEE, 0xFA, 0xFF, 0xFF, 0x48, 0x8B, 0x5F, 0x78, 0x8B, 0x44, 0x24, 0x5C, 0x89, 0xC5, 0x41,
    0x83, 0xF9, 0x02, 0x0F, 0x86, 0x63, 0x03, 0x00, 0x00, 0xC1, 0xE8, 0x02, 0x4C, 0x89, 0xF2, 0x66,
    0x0F, 0xEF, 0xC0, 0x48, 0xC1, 0xE0, 0x04, 0x4C, 0x01, 0xF0, 0x0F, 0x10, 0x12, 0x48, 0x83, 0xC2,
    0x10, 0x0F, 0x59, 0xD2, 0xF3, 0x0F, 0x58, 0xC2, 0x0F, 0x28, 0xCA, 0x0F, 0xC6, 0xCA, 0x55, 0xF3,
    0x0F, 0x58, 0xC8, 0x0F, 0x28, 0xC2, 0x0F, 0x15, 0xC2, 0x0F, 0xC6, 0xD2, 0xFF, 0xF3, 0x0F, 0x58,
    0xC1, 0xF3, 0x0F, 0x58, 0xC2, 0x48, 0x39, 0xD0, 0x75, 0xD0, 0x8B, 0x7C, 0x24, 0x5C, 0x89, 0xF8,
    0x83, 0xE0, 0xFC, 0x83, 0xE7, 0x03, 0x0F, 0x84, 0x0B, 0x02, 0x00, 0x00, 0x48, 0x63, 0xC8, 0x8B,
    0x7C, 0x24, 0x5C, 0xF3, 0x41, 0x0F, 0x10, 0x0C, 0x8E, 0x48, 0x8D, 0x14, 0x8D, 0x00, 0x00, 0x00,
    0x00, 0x8D, 0x48, 0x01, 0xF3, 0x0F, 0x59, 0xC9, 0xF3, 0x0F, 0x58, 0xC1, 0x39, 0xCF, 0x0F, 0x8E,
    0x0E, 0x02, 0x00, 0x00, 0xF3, 0x41, 0x0F, 0x10, 0x4C, 0x16, 0x04, 0x83, 0xC0, 0x02, 0xF3, 0x0F,
    0x59, 0xC9, 0xF3, 0x0F, 0x58, 0xC1, 0x39, 0xC7, 0x0F, 0x8E, 0xC9, 0x01, 0x00, 0x00, 0xF3, 0x41,
    0x0F, 0x10, 0x4C, 0x16, 0x08, 0xF3, 0x0F, 0x59, 0xC9, 0xF3, 0x0F, 0x58, 0xC8, 0xF3, 0x0F, 0x5E]

noncomputable def bytes5 : List UInt8 :=
  [0xCB, 0xF3, 0x0F, 0x58, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x28, 0xC1, 0x66, 0x0F, 0xEF, 0xC9,
    0x0F, 0x2E, 0xC8, 0x0F, 0x87, 0xB7, 0x01, 0x00, 0x00, 0xF3, 0x0F, 0x51, 0xC0, 0xF3, 0x0F, 0x10,
    0x0D, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x5E, 0xC8, 0x48, 0x8D, 0x53, 0x04, 0x4C, 0x89, 0xF0,
    0x48, 0x29, 0xD0, 0x48, 0x83, 0xF8, 0x08, 0x0F, 0x86, 0xD5, 0x01, 0x00, 0x00, 0x41, 0x83, 0xF9,
    0x02, 0x0F, 0x86, 0x80, 0x02, 0x00, 0x00, 0x8B, 0x54, 0x24, 0x5C, 0x0F, 0x28, 0xD1, 0x31, 0xC0,
    0x0F, 0xC6, 0xD2, 0x00, 0xC1, 0xEA, 0x02, 0x48, 0xC1, 0xE2, 0x04, 0x41, 0x0F, 0x10, 0x04, 0x06,
    0x0F, 0x10, 0x24, 0x03, 0x0F, 0x59, 0xC2, 0x0F, 0x59, 0xC4, 0x41, 0x0F, 0x11, 0x04, 0x06, 0x48,
    0x83, 0xC0, 0x10, 0x48, 0x39, 0xC2, 0x75, 0xE3, 0x8B, 0x7C, 0x24, 0x5C, 0x89, 0xF8, 0x83, 0xE0,
    0xFC, 0x89, 0xC2, 0x39, 0xC7, 0x74, 0x4E, 0x29, 0xC7, 0x89, 0xFD, 0x83, 0xFF, 0x01, 0x74, 0x32,
    0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x96, 0x0F, 0x28, 0xD1, 0x0F, 0xC6, 0xD2, 0xE0, 0xF3, 0x0F, 0x7E,
    0xD2, 0x0F, 0x59, 0xC2, 0xF3, 0x0F, 0x7E, 0x14, 0x93, 0xF3, 0x0F, 0x7E, 0xC0, 0x0F, 0x59, 0xC2,
    0x41, 0x0F, 0x13, 0x04, 0x96, 0x40, 0xF6, 0xC5, 0x01, 0x74, 0x1A, 0x89, 0xEA, 0x83, 0xE2, 0xFE,
    0x01, 0xD0, 0x48, 0x98, 0x49, 0x8D, 0x14, 0x86, 0xF3, 0x0F, 0x59, 0x0A, 0xF3, 0x0F, 0x59, 0x0C,
    0x83, 0xF3, 0x0F, 0x11, 0x0A, 0x8B, 0x6C, 0x24, 0x5C, 0x4C, 0x8B, 0x7C, 0x24, 0x70, 0x4C, 0x89,
    0xF6, 0x89, 0xEA, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x38,
    0x89, 0xE9, 0x4C, 0x89, 0xFE, 0x48, 0x8B, 0x98, 0xF0, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x90, 0x80,
    0x00, 0x00, 0x00, 0x44, 0x8B, 0x40, 0x14, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x81, 0xC4, 0x38, 0x01, 0x00, 0x00, 0x48, 0x89, 0xD8, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0xC3, 0x48, 0x8B, 0x8C, 0x24, 0xD8, 0x00, 0x00, 0x00, 0x48, 0x01, 0x8C, 0x24,
    0xB8, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x38, 0x48, 0x8B, 0xBC, 0x24, 0xB8, 0x00, 0x00,
    0x00, 0x48, 0x83, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x01, 0x48, 0x8B, 0x84, 0x24, 0xB0, 0x00,
    0x00, 0x00, 0x39, 0x41, 0x08, 0x0F, 0x8E, 0x7A, 0xFF, 0xFF, 0xFF, 0x89, 0x44, 0x24, 0x2C, 0x48,
    0x8D, 0x04, 0xBD, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xC8, 0x00, 0x00, 0x00, 0xE9,
    0x3B, 0xEE, 0xFF, 0xFF, 0x44, 0x89, 0xE2, 0x31, 0xC0, 0x31, 0xC9, 0xE9, 0x59, 0xF8, 0xFF, 0xFF,
    0xF3, 0x41, 0x0F, 0x10, 0x06, 0x66, 0x0F, 0xEF, 0xC9, 0x31, 0xC0, 0x31, 0xD2, 0xF3, 0x0F, 0x59,
    0xC0, 0xF3, 0x0F, 0x58, 0xC1, 0xE9, 0x5D, 0xF7, 0xFF, 0xFF, 0x31, 0xC9, 0x31, 0xC0, 0xE9, 0x82,
    0xF6, 0xFF, 0xFF, 0x89, 0xF9, 0x31, 0xD2, 0x31, 0xC0, 0xE9, 0x77, 0xFA, 0xFF, 0xFF, 0x31, 0xC0,
    0x31, 0xF6, 0xE9, 0x56, 0xED, 0xFF, 0xFF, 0xF3, 0x0F, 0x5E, 0xC3, 0x66, 0x0F, 0xEF, 0xC9, 0xF3,
    0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x2E, 0xC8, 0x0F, 0x86, 0x49, 0xFE, 0xFF, 0xFF,
    0x44, 0x89, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x4C, 0x24, 0x08, 0xEB,
    0x1A, 0x90, 0xF3, 0x0F, 0x5E, 0xC3, 0x66, 0x0F, 0xEF, 0xC9, 0xF3, 0x0F, 0x58, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x0F, 0x2E, 0xC8, 0x77, 0xD9, 0xF3, 0x0F, 0x51, 0xC0, 0xF3, 0x0F, 0x10, 0x0D, 0x00,
    0x00, 0x00, 0x00, 0x83, 0x7C, 0x24, 0x5C, 0x01, 0xF3, 0x0F, 0x5E, 0xC8, 0x0F, 0x85, 0x17, 0xFE,
    0xFF, 0xFF, 0x31, 0xC0, 0xF3, 0x41, 0x0F, 0x10, 0x04, 0x06, 0xF3, 0x0F, 0x59, 0xC1, 0xF3, 0x0F,
    0x59, 0x04, 0x03, 0xF3, 0x41, 0x0F, 0x11, 0x04, 0x06, 0x48, 0x83, 0xC0, 0x04, 0x48, 0x39, 0x84,
    0x24, 0xA8, 0x00, 0x00, 0x00, 0x75, 0xDD, 0xE9, 0x99, 0xFE, 0xFF, 0xFF, 0x48, 0x8B, 0x44, 0x24,
    0x38, 0x8B, 0x4C, 0x24, 0x5C, 0x48, 0x8B, 0x58, 0x78, 0x85, 0xC9, 0x0F, 0x8E, 0xC9, 0x00, 0x00,
    0x00, 0x8B, 0x44, 0x24, 0x5C, 0x66, 0x0F, 0xEF, 0xDB, 0xF3, 0x0F, 0x2A, 0xD8, 0x44, 0x8D, 0x48,
    0xFF, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x48, 0x05, 0xB0, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24,
    0x70, 0xE9, 0xD3, 0xFC, 0xFF, 0xFF, 0x48, 0x89, 0xF8, 0x66, 0x0F, 0xEF, 0xDB, 0x45, 0x31, 0xC0,
    0x45, 0x31, 0xD2, 0x48, 0x8D, 0xBF, 0xB0, 0x00, 0x00, 0x00, 0x48, 0x05, 0xC0, 0x00, 0x00, 0x00,
    0x48, 0xC7, 0x84, 0x24, 0xB0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x2A, 0x5C,
    0x24, 0x5C, 0xC7, 0x44, 0x24, 0x2C, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7C, 0x24, 0x70, 0x48,
    0x89, 0x84, 0x24, 0xE0, 0x00, 0x00, 0x00, 0xE9, 0x9E, 0xEC, 0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xC0,
    0x31, 0xC0, 0xE9, 0xE5, 0xFC, 0xFF, 0xFF, 0x31, 0xC0, 0x31, 0xD2, 0xE9, 0xC0, 0xFD, 0xFF, 0xFF,
    0x44, 0x89, 0x4C, 0x24, 0x20, 0x44, 0x89, 0x5C, 0x24, 0x18, 0x4C, 0x89, 0x44, 0x24, 0x10, 0x4C,
    0x89, 0x54, 0x24, 0x08, 0xF3, 0x0F, 0x11, 0x5C, 0x24, 0x40, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C,
    0x8B, 0x54, 0x24, 0x08, 0x4C, 0x8B, 0x44, 0x24, 0x10, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00,
    0x00, 0x44, 0x8B, 0x5C, 0x24, 0x18, 0x44, 0x8B, 0x4C, 0x24, 0x20, 0xF3, 0x0F, 0x10, 0x5C, 0x24,
    0x40, 0xF3, 0x0F, 0x5E, 0xD0, 0xE9, 0x6B, 0xEB, 0xFF, 0xFF, 0x48, 0x05, 0xB0, 0x00, 0x00, 0x00,
    0x48, 0x89, 0x44, 0x24, 0x70, 0xE9, 0xAB, 0xFD, 0xFF, 0xFF]

noncomputable def instrs0 : List (Nat × Nat) :=
  [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 1), (0x9, 1), (0xa, 3), (0xd, 7), (0x14, 2),
    (0x16, 3), (0x19, 7), (0x20, 5), (0x25, 3), (0x28, 3), (0x2b, 4), (0x2f, 5), (0x34, 3),
    (0x37, 1), (0x38, 2), (0x3a, 7), (0x41, 2), (0x43, 1), (0x44, 2), (0x46, 3), (0x49, 8),
    (0x51, 7), (0x58, 3), (0x5b, 7), (0x62, 3), (0x65, 1), (0x66, 2), (0x68, 4), (0x6c, 4),
    (0x70, 3), (0x73, 4), (0x77, 3), (0x7a, 8), (0x82, 2), (0x84, 4), (0x88, 3), (0x8b, 3),
    (0x8e, 5), (0x93, 3), (0x96, 5), (0x9b, 2), (0x9d, 6), (0xa3, 8), (0xab, 4), (0xaf, 4),
    (0xb3, 5), (0xb8, 4), (0xbc, 4), (0xc0, 2), (0xc2, 3), (0xc5, 3), (0xc8, 4), (0xcc, 4),
    (0xd0, 4), (0xd4, 4), (0xd8, 7), (0xdf, 2), (0xe1, 8), (0xe9, 8), (0xf1, 5), (0xf6, 3),
    (0xf9, 5), (0xfe, 4), (0x102, 8), (0x10a, 3), (0x10d, 2), (0x10f, 4), (0x113, 8), (0x11b, 8),
    (0x123, 4), (0x127, 8), (0x12f, 2), (0x131, 6), (0x137, 7), (0x13e, 4), (0x142, 3), (0x145, 12),
    (0x151, 5), (0x156, 7), (0x15d, 3), (0x160, 4), (0x164, 8), (0x16c, 8), (0x174, 4), (0x178, 6),
    (0x17e, 4), (0x182, 3), (0x185, 4), (0x189, 3), (0x18c, 4), (0x190, 3), (0x193, 11),
    (0x19e, 11), (0x1a9, 11), (0x1b4, 11), (0x1bf, 11), (0x1ca, 6), (0x1d0, 3), (0x1d3, 4),
    (0x1d7, 3), (0x1da, 4), (0x1de, 3), (0x1e1, 4), (0x1e5, 4), (0x1e9, 3), (0x1ec, 3), (0x1ef, 4),
    (0x1f3, 4), (0x1f7, 4), (0x1fb, 3), (0x1fe, 2), (0x200, 4), (0x204, 2), (0x206, 3), (0x209, 2),
    (0x20b, 2), (0x20d, 3), (0x210, 4), (0x214, 6), (0x21a, 8), (0x222, 3), (0x225, 4), (0x229, 4),
    (0x22d, 2), (0x22f, 2), (0x231, 7), (0x238, 3), (0x23b, 4), (0x23f, 4), (0x243, 2), (0x245, 2),
    (0x247, 7), (0x24e, 4), (0x252, 4), (0x256, 4), (0x25a, 8), (0x262, 4), (0x266, 4), (0x26a, 3),
    (0x26d, 6), (0x273, 4), (0x277, 8), (0x27f, 4), (0x283, 4), (0x287, 3), (0x28a, 6), (0x290, 5),
    (0x295, 3), (0x298, 3), (0x29b, 4), (0x29f, 6), (0x2a5, 4), (0x2a9, 3), (0x2ac, 3), (0x2af, 4),
    (0x2b3, 6), (0x2b9, 4), (0x2bd, 6), (0x2c3, 3), (0x2c6, 3), (0x2c9, 4), (0x2cd, 2), (0x2cf, 2),
    (0x2d1, 4), (0x2d5, 4), (0x2d9, 5), (0x2de, 4), (0x2e2, 3), (0x2e5, 3), (0x2e8, 4), (0x2ec, 4),
    (0x2f0, 3), (0x2f3, 2), (0x2f5, 4), (0x2f9, 2), (0x2fb, 3), (0x2fe, 2), (0x300, 2), (0x302, 2),
    (0x304, 2), (0x306, 3), (0x309, 2), (0x30b, 6), (0x311, 3), (0x314, 4), (0x318, 4), (0x31c, 4),
    (0x320, 3), (0x323, 6), (0x329, 4), (0x32d, 3), (0x330, 4), (0x334, 4), (0x338, 2), (0x33a, 2),
    (0x33c, 4), (0x340, 3), (0x343, 2), (0x345, 3), (0x348, 6), (0x34e, 5), (0x353, 5), (0x358, 4),
    (0x35c, 5), (0x361, 5), (0x366, 8), (0x36e, 4), (0x372, 8), (0x37a, 3), (0x37d, 8), (0x385, 4),
    (0x389, 8), (0x391, 8), (0x399, 8), (0x3a1, 3), (0x3a4, 9), (0x3ad, 5), (0x3b2, 3), (0x3b5, 3),
    (0x3b8, 5), (0x3bd, 3), (0x3c0, 5), (0x3c5, 5), (0x3ca, 3), (0x3cd, 3), (0x3d0, 8), (0x3d8, 3),
    (0x3db, 5), (0x3e0, 7), (0x3e7, 4), (0x3eb, 4), (0x3ef, 3), (0x3f2, 3), (0x3f5, 8), (0x3fd, 5),
    (0x402, 7), (0x409, 4), (0x40d, 3), (0x410, 8), (0x418, 5), (0x41d, 3), (0x420, 3), (0x423, 5),
    (0x428, 4), (0x42c, 5), (0x431, 3), (0x434, 7), (0x43b, 8), (0x443, 3), (0x446, 5), (0x44b, 3),
    (0x44e, 5), (0x453, 6), (0x459, 4), (0x45d, 8), (0x465, 5), (0x46a, 3), (0x46d, 5), (0x472, 3),
    (0x475, 8), (0x47d, 3), (0x480, 6), (0x486, 6), (0x48c, 4), (0x490, 6), (0x496, 6), (0x49c, 4),
    (0x4a0, 3), (0x4a3, 8), (0x4ab, 4), (0x4af, 1), (0x4b0, 2), (0x4b2, 4), (0x4b6, 6), (0x4bc, 5),
    (0x4c1, 3), (0x4c4, 8), (0x4cc, 3), (0x4cf, 6), (0x4d5, 4), (0x4d9, 6), (0x4df, 5), (0x4e4, 9),
    (0x4ed, 9), (0x4f6, 8), (0x4fe, 2), (0x500, 6), (0x506, 7), (0x50d, 3), (0x510, 3), (0x513, 4),
    (0x517, 4), (0x51b, 4), (0x51f, 4), (0x523, 4), (0x527, 4), (0x52b, 3), (0x52e, 5), (0x533, 2),
    (0x538, 6), (0x53e, 7), (0x545, 3), (0x548, 3), (0x54b, 4), (0x54f, 4), (0x553, 4), (0x557, 4),
    (0x55b, 4), (0x55f, 3), (0x562, 4), (0x566, 3), (0x569, 5), (0x56e, 7), (0x575, 7), (0x57c, 3),
    (0x57f, 4), (0x583, 4), (0x587, 4), (0x58b, 4), (0x58f, 4), (0x593, 4), (0x597, 3), (0x59a, 6),
    (0x5a0, 4), (0x5a4, 3), (0x5a7, 6), (0x5ad, 5), (0x5b2, 3), (0x5b5, 5), (0x5ba, 4), (0x5be, 3),
    (0x5c1, 5), (0x5c6, 7), (0x5cd, 5), (0x5d2, 5), (0x5d7, 7), (0x5de, 3), (0x5e1, 3), (0x5e4, 8),
    (0x5ec, 2), (0x5ee, 8), (0x5f6, 3), (0x5f9, 4), (0x5fd, 3), (0x600, 7), (0x607, 3), (0x60a, 5),
    (0x60f, 7), (0x616, 3), (0x619, 3), (0x61c, 5), (0x621, 5), (0x626, 4), (0x62a, 3), (0x62d, 8),
    (0x635, 5), (0x63a, 3), (0x63d, 3), (0x640, 4), (0x644, 2), (0x646, 6), (0x64c, 8), (0x654, 3),
    (0x657, 8), (0x65f, 8), (0x667, 3), (0x66a, 6), (0x670, 5), (0x675, 4), (0x679, 3), (0x67c, 7),
    (0x683, 7), (0x68a, 3), (0x68d, 5), (0x692, 2), (0x694, 4), (0x698, 5), (0x69d, 8), (0x6a5, 5),
    (0x6aa, 4), (0x6ae, 5), (0x6b3, 2), (0x6b5, 6), (0x6bb, 2), (0x6bd, 4), (0x6c1, 7), (0x6c8, 3),
    (0x6cb, 1), (0x6cc, 4), (0x6d0, 3), (0x6d3, 7), (0x6da, 3), (0x6dd, 3), (0x6e0, 8), (0x6e8, 3),
    (0x6eb, 8), (0x6f3, 4), (0x6f7, 2), (0x6f9, 6), (0x6ff, 3), (0x702, 5), (0x707, 6), (0x70d, 3),
    (0x710, 5), (0x715, 4), (0x719, 4), (0x71d, 4), (0x721, 4), (0x725, 4), (0x729, 2), (0x72b, 11),
    (0x736, 11), (0x741, 11), (0x74c, 4), (0x750, 4), (0x754, 4), (0x758, 4), (0x75c, 3),
    (0x75f, 4), (0x763, 3), (0x766, 3), (0x769, 4), (0x76d, 3), (0x770, 4), (0x774, 4), (0x778, 4),
    (0x77c, 4), (0x780, 3), (0x783, 2), (0x785, 2), (0x787, 3), (0x78a, 3), (0x78d, 2), (0x78f, 3),
    (0x792, 4), (0x796, 3), (0x799, 6), (0x79f, 6), (0x7a5, 3), (0x7a8, 4), (0x7ac, 2), (0x7ae, 2),
    (0x7b0, 3), (0x7b3, 3), (0x7b6, 4), (0x7ba, 3), (0x7bd, 6), (0x7c3, 6), (0x7c9, 4), (0x7cd, 2),
    (0x7cf, 2), (0x7d1, 2), (0x7d3, 4), (0x7d7, 3), (0x7da, 6), (0x7e0, 6), (0x7e6, 4), (0x7ea, 4),
    (0x7ee, 3), (0x7f1, 6), (0x7f7, 3), (0x7fa, 4), (0x7fe, 4), (0x802, 5), (0x807, 4), (0x80b, 3),
    (0x80e, 6), (0x814, 3), (0x817, 2), (0x819, 4), (0x81d, 2), (0x81f, 2), (0x821, 5), (0x826, 6),
    (0x82c, 2), (0x82e, 4), (0x832, 5), (0x837, 3), (0x83a, 3), (0x83d, 5), (0x842, 5), (0x847, 5),
    (0x84c, 4), (0x850, 5), (0x855, 5), (0x85a, 4), (0x85e, 2), (0x860, 8), (0x868, 4), (0x86c, 4),
    (0x870, 5), (0x875, 4), (0x879, 4), (0x87d, 3), (0x880, 3), (0x883, 2), (0x885, 5), (0x88a, 4),
    (0x88e, 4), (0x892, 6), (0x898, 3), (0x89b, 3), (0x89e, 2), (0x8a0, 4), (0x8a4, 6), (0x8aa, 6),
    (0x8b0, 4), (0x8b4, 5)]

noncomputable def instrs1 : List (Nat × Nat) :=
  [(0x8b9, 6), (0x8bf, 5), (0x8c4, 4), (0x8c8, 3), (0x8cb, 2), (0x8cd, 5), (0x8d2, 4), (0x8d6, 3),
    (0x8d9, 6), (0x8df, 5), (0x8e4, 8), (0x8ec, 3), (0x8ef, 4), (0x8f3, 4), (0x8f7, 11),
    (0x902, 11), (0x90d, 3), (0x910, 3), (0x913, 4), (0x917, 3), (0x91a, 4), (0x91e, 3), (0x921, 2),
    (0x923, 4), (0x927, 2), (0x929, 3), (0x92c, 3), (0x92f, 2), (0x931, 2), (0x933, 4), (0x937, 2),
    (0x939, 4), (0x93d, 2), (0x93f, 5), (0x944, 3), (0x947, 4), (0x94b, 7), (0x952, 3), (0x955, 5),
    (0x95a, 5), (0x95f, 3), (0x962, 4), (0x966, 3), (0x969, 2), (0x96b, 3), (0x96e, 2), (0x970, 5),
    (0x975, 3), (0x978, 4), (0x97c, 4), (0x980, 4), (0x984, 4), (0x988, 5), (0x98d, 5), (0x992, 3),
    (0x995, 2), (0x997, 5), (0x99c, 7), (0x9a3, 3), (0x9a6, 5), (0x9ab, 3), (0x9ae, 5), (0x9b3, 2),
    (0x9b5, 5), (0x9ba, 7), (0x9c1, 3), (0x9c4, 6), (0x9ca, 4), (0x9ce, 5), (0x9d3, 4), (0x9d7, 4),
    (0x9db, 5), (0x9e0, 3), (0x9e3, 6), (0x9e9, 4), (0x9ed, 3), (0x9f0, 3), (0x9f3, 4), (0x9f7, 6),
    (0x9fd, 5), (0xa02, 6), (0xa08, 3), (0xa0b, 2), (0xa0d, 4), (0xa11, 11), (0xa1c, 11),
    (0xa27, 9), (0xa30, 4), (0xa34, 4), (0xa38, 3), (0xa3b, 3), (0xa3e, 4), (0xa42, 4), (0xa46, 3),
    (0xa49, 2), (0xa4b, 2), (0xa4d, 3), (0xa50, 2), (0xa52, 2), (0xa54, 2), (0xa56, 3), (0xa59, 3),
    (0xa5c, 4), (0xa60, 2), (0xa62, 4), (0xa66, 3), (0xa69, 3), (0xa6c, 6), (0xa72, 4), (0xa76, 4),
    (0xa7a, 3), (0xa7d, 6), (0xa83, 4), (0xa87, 3), (0xa8a, 5), (0xa8f, 4), (0xa93, 2), (0xa95, 4),
    (0xa99, 3), (0xa9c, 3), (0xa9f, 4), (0xaa3, 3), (0xaa6, 6), (0xaac, 4), (0xab0, 4), (0xab4, 5),
    (0xab9, 4), (0xabd, 3), (0xac0, 5), (0xac5, 3), (0xac8, 3), (0xacb, 2), (0xacd, 4), (0xad1, 3),
    (0xad4, 5), (0xad9, 3), (0xadc, 4), (0xae0, 6), (0xae6, 2), (0xae8, 8), (0xaf0, 5), (0xaf5, 4),
    (0xaf9, 5), (0xafe, 5), (0xb03, 4), (0xb07, 3), (0xb0a, 2), (0xb0c, 5), (0xb11, 4), (0xb15, 3),
    (0xb18, 5), (0xb1d, 3), (0xb20, 3), (0xb23, 6), (0xb29, 7), (0xb30, 5), (0xb35, 5), (0xb3a, 4),
    (0xb3e, 3), (0xb41, 5), (0xb46, 3), (0xb49, 6), (0xb4f, 8), (0xb57, 8), (0xb5f, 3), (0xb62, 3),
    (0xb65, 5), (0xb6a, 7), (0xb71, 3), (0xb74, 5), (0xb79, 3), (0xb7c, 5), (0xb81, 3), (0xb84, 3),
    (0xb87, 3), (0xb8a, 7), (0xb91, 8), (0xb99, 3), (0xb9c, 4), (0xba0, 3), (0xba3, 5), (0xba8, 3),
    (0xbab, 5), (0xbb0, 6), (0xbb6, 4), (0xbba, 6), (0xbc0, 4), (0xbc4, 3), (0xbc7, 3), (0xbca, 4),
    (0xbce, 6), (0xbd4, 8), (0xbdc, 3), (0xbdf, 6), (0xbe5, 3), (0xbe8, 2), (0xbea, 4), (0xbee, 5),
    (0xbf3, 4), (0xbf7, 3), (0xbfa, 5), (0xbff, 4), (0xc03, 3), (0xc06, 2), (0xc08, 3), (0xc0b, 3),
    (0xc0e, 2), (0xc10, 3), (0xc13, 6), (0xc19, 3), (0xc1c, 2), (0xc1e, 3), (0xc21, 2), (0xc23, 6),
    (0xc29, 5), (0xc2e, 3), (0xc31, 5), (0xc36, 3), (0xc39, 2), (0xc3b, 3), (0xc3e, 2), (0xc40, 2),
    (0xc42, 4), (0xc46, 4), (0xc4a, 5), (0xc4f, 4), (0xc53, 5), (0xc58, 8), (0xc60, 4), (0xc64, 7),
    (0xc6b, 6), (0xc71, 3), (0xc74, 3), (0xc77, 4), (0xc7b, 3), (0xc7e, 4), (0xc82, 3), (0xc85, 11),
    (0xc90, 3), (0xc93, 4), (0xc97, 3), (0xc9a, 4), (0xc9e, 3), (0xca1, 4), (0xca5, 4), (0xca9, 3),
    (0xcac, 3), (0xcaf, 4), (0xcb3, 4), (0xcb7, 4), (0xcbb, 3), (0xcbe, 2), (0xcc0, 3), (0xcc3, 3),
    (0xcc6, 4), (0xcca, 6), (0xcd0, 3), (0xcd3, 6), (0xcd9, 8), (0xce1, 3), (0xce4, 4), (0xce8, 4),
    (0xcec, 3), (0xcef, 6), (0xcf5, 7), (0xcfc, 3), (0xcff, 4), (0xd03, 4), (0xd07, 3), (0xd0a, 6),
    (0xd10, 7), (0xd17, 4), (0xd1b, 4), (0xd1f, 4), (0xd23, 9), (0xd2c, 8), (0xd34, 3), (0xd37, 6),
    (0xd3d, 4), (0xd41, 8), (0xd49, 4), (0xd4d, 8), (0xd55, 3), (0xd58, 5), (0xd5d, 3), (0xd60, 4),
    (0xd64, 6), (0xd6a, 4), (0xd6e, 3), (0xd71, 3), (0xd74, 4), (0xd78, 6), (0xd7e, 8), (0xd86, 6),
    (0xd8c, 3), (0xd8f, 3), (0xd92, 5), (0xd97, 2), (0xd99, 3), (0xd9c, 4), (0xda0, 4), (0xda4, 5),
    (0xda9, 4), (0xdad, 3), (0xdb0, 3), (0xdb3, 4), (0xdb7, 4), (0xdbb, 3), (0xdbe, 2), (0xdc0, 3),
    (0xdc3, 3), (0xdc6, 2), (0xdc8, 3), (0xdcb, 2), (0xdcd, 3), (0xdd0, 2), (0xdd2, 3), (0xdd5, 2),
    (0xdd7, 6), (0xddd, 3), (0xde0, 8), (0xde8, 4), (0xdec, 4), (0xdf0, 3), (0xdf3, 4), (0xdf7, 6),
    (0xdfd, 4), (0xe01, 3), (0xe04, 4), (0xe08, 3), (0xe0b, 2), (0xe0d, 3), (0xe10, 2), (0xe12, 2),
    (0xe14, 8), (0xe1c, 6), (0xe22, 5), (0xe27, 5), (0xe2c, 5), (0xe31, 5), (0xe36, 3), (0xe39, 3),
    (0xe3c, 5), (0xe41, 3), (0xe44, 5), (0xe49, 5), (0xe4e, 3), (0xe51, 3), (0xe54, 8), (0xe5c, 8),
    (0xe64, 5), (0xe69, 7), (0xe70, 4), (0xe74, 3), (0xe77, 3), (0xe7a, 5), (0xe7f, 7), (0xe86, 4),
    (0xe8a, 3), (0xe8d, 7), (0xe94, 5), (0xe99, 3), (0xe9c, 3), (0xe9f, 3), (0xea2, 5), (0xea7, 2),
    (0xea9, 5), (0xeae, 6), (0xeb4, 8), (0xebc, 8), (0xec4, 3), (0xec7, 5), (0xecc, 5), (0xed1, 6),
    (0xed7, 3), (0xeda, 3), (0xedd, 3), (0xee0, 5), (0xee5, 4), (0xee9, 4), (0xeed, 3), (0xef0, 7),
    (0xef7, 6), (0xefd, 5), (0xf02, 6), (0xf08, 3), (0xf0b, 4), (0xf0f, 4), (0xf13, 3), (0xf16, 6),
    (0xf1c, 4), (0xf20, 5), (0xf25, 6), (0xf2b, 3), (0xf2e, 2), (0xf30, 5), (0xf35, 3), (0xf38, 8),
    (0xf40, 8), (0xf48, 3), (0xf4b, 5), (0xf50, 3), (0xf53, 3), (0xf56, 5), (0xf5b, 5), (0xf60, 3),
    (0xf63, 3), (0xf66, 8), (0xf6e, 3), (0xf71, 7), (0xf78, 4), (0xf7c, 3), (0xf7f, 5), (0xf84, 3),
    (0xf87, 5), (0xf8c, 6), (0xf92, 4), (0xf96, 3), (0xf99, 5), (0xf9e, 8), (0xfa6, 8), (0xfae, 8),
    (0xfb6, 9), (0xfbf, 3), (0xfc2, 6), (0xfc8, 4), (0xfcc, 3), (0xfcf, 3), (0xfd2, 4), (0xfd6, 6),
    (0xfdc, 4), (0xfe0, 6), (0xfe6, 3), (0xfe9, 2), (0xfeb, 2), (0xfed, 4), (0xff1, 4), (0xff5, 5),
    (0xffa, 3), (0xffd, 5), (0x1002, 4), (0x1006, 3), (0x1009, 2), (0x100b, 4), (0x100f, 2),
    (0x1011, 3), (0x1014, 2), (0x1016, 2), (0x1018, 2), (0x101a, 2), (0x101c, 2), (0x101e, 3),
    (0x1021, 2), (0x1023, 6), (0x1029, 5), (0x102e, 3), (0x1031, 5), (0x1036, 3), (0x1039, 2),
    (0x103b, 2), (0x103d, 3), (0x1040, 2), (0x1042, 3), (0x1045, 4), (0x1049, 4), (0x104d, 5),
    (0x1052, 4), (0x1056, 8), (0x105e, 9), (0x1067, 8), (0x106f, 3), (0x1072, 5), (0x1077, 3),
    (0x107a, 6), (0x1080, 4), (0x1084, 4), (0x1088, 8), (0x1090, 4), (0x1094, 6), (0x109a, 4),
    (0x109e, 2), (0x10a0, 5), (0x10a5, 3), (0x10a8, 2), (0x10aa, 2), (0x10ac, 5), (0x10b1, 3),
    (0x10b4, 3), (0x10b7, 5), (0x10bc, 2), (0x10be, 7), (0x10c5, 5), (0x10ca, 5), (0x10cf, 5),
    (0x10d4, 5), (0x10d9, 4), (0x10dd, 3), (0x10e0, 4), (0x10e4, 3), (0x10e7, 6), (0x10ed, 5),
    (0x10f2, 3), (0x10f5, 3), (0x10f8, 5), (0x10fd, 3), (0x1100, 5), (0x1105, 3), (0x1108, 3),
    (0x110b, 4), (0x110f, 9), (0x1118, 8), (0x1120, 9)]

noncomputable def instrs2 : List (Nat × Nat) :=
  [(0x1129, 5), (0x112e, 5), (0x1133, 9), (0x113c, 4), (0x1140, 3), (0x1143, 5), (0x1148, 3),
    (0x114b, 6), (0x1151, 3), (0x1154, 8), (0x115c, 4), (0x1160, 9), (0x1169, 2), (0x116b, 3),
    (0x116e, 3), (0x1171, 3), (0x1174, 5), (0x1179, 3), (0x117c, 5), (0x1181, 5), (0x1186, 5),
    (0x1190, 2), (0x1192, 2), (0x1194, 5), (0x1199, 9), (0x11a2, 4), (0x11a6, 8), (0x11ae, 3),
    (0x11b1, 2), (0x11b3, 4), (0x11b7, 8), (0x11bf, 4), (0x11c3, 4), (0x11c7, 6), (0x11cd, 8),
    (0x11d5, 3), (0x11d8, 2), (0x11da, 6), (0x11e0, 4), (0x11e4, 6), (0x11ea, 5), (0x11ef, 4),
    (0x11f3, 8), (0x11fb, 2), (0x11fd, 5), (0x1202, 8), (0x120a, 9), (0x1213, 4), (0x1217, 4),
    (0x121b, 3), (0x121e, 6), (0x1224, 5), (0x1229, 5), (0x122e, 5), (0x1233, 2), (0x1238, 8),
    (0x1240, 9), (0x1249, 4), (0x124d, 4), (0x1251, 3), (0x1254, 6), (0x125a, 5), (0x125f, 5),
    (0x1264, 8), (0x126c, 5), (0x1271, 4), (0x1275, 5), (0x1280, 2), (0x1282, 6), (0x1288, 5),
    (0x128d, 6), (0x1293, 4), (0x1297, 8), (0x129f, 2), (0x12a1, 5), (0x12a6, 5), (0x12ab, 4),
    (0x12af, 7), (0x12b6, 5), (0x12bb, 2), (0x12bd, 6), (0x12c3, 5), (0x12c8, 6), (0x12ce, 4),
    (0x12d2, 8), (0x12da, 2), (0x12dc, 5), (0x12e1, 8), (0x12e9, 4), (0x12ed, 7), (0x12f4, 6),
    (0x12fa, 4), (0x12fe, 2), (0x1300, 5), (0x1305, 4), (0x1309, 2), (0x130b, 6), (0x1311, 4),
    (0x1315, 5), (0x131a, 5), (0x131f, 4), (0x1323, 8), (0x132b, 2), (0x132d, 5), (0x1332, 5),
    (0x1337, 7), (0x133e, 5), (0x1343, 4), (0x1347, 4), (0x134b, 2), (0x134d, 4), (0x1351, 6),
    (0x1357, 3), (0x135a, 3), (0x135d, 4), (0x1361, 4), (0x1365, 3), (0x1368, 3), (0x136b, 4),
    (0x136f, 3), (0x1372, 4), (0x1376, 3), (0x1379, 4), (0x137d, 4), (0x1381, 3), (0x1384, 3),
    (0x1387, 4), (0x138b, 4), (0x138f, 4), (0x1393, 3), (0x1396, 2), (0x1398, 4), (0x139c, 2),
    (0x139e, 3), (0x13a1, 3), (0x13a4, 6), (0x13aa, 3), (0x13ad, 4), (0x13b1, 6), (0x13b7, 8),
    (0x13bf, 3), (0x13c2, 4), (0x13c6, 4), (0x13ca, 2), (0x13cc, 6), (0x13d2, 7), (0x13d9, 3),
    (0x13dc, 4), (0x13e0, 4), (0x13e4, 2), (0x13e6, 6), (0x13ec, 7), (0x13f3, 4), (0x13f7, 4),
    (0x13fb, 4), (0x13ff, 8), (0x1407, 3), (0x140a, 4), (0x140e, 3), (0x1411, 6), (0x1417, 4),
    (0x141b, 8), (0x1423, 4), (0x1427, 4), (0x142b, 3), (0x142e, 3), (0x1431, 4), (0x1435, 6),
    (0x143b, 4), (0x143f, 6), (0x1445, 4), (0x1449, 3), (0x144c, 2), (0x144e, 4), (0x1452, 3),
    (0x1455, 4), (0x1459, 5), (0x145e, 4), (0x1462, 3), (0x1465, 3), (0x1468, 5), (0x146d, 4),
    (0x1471, 3), (0x1474, 2), (0x1476, 4), (0x147a, 2), (0x147c, 3), (0x147f, 2), (0x1481, 2),
    (0x1483, 2), (0x1485, 2), (0x1487, 2), (0x1489, 3), (0x148c, 2), (0x148e, 6), (0x1494, 3),
    (0x1497, 4), (0x149b, 4), (0x149f, 3), (0x14a2, 5), (0x14a7, 4), (0x14ab, 3), (0x14ae, 5),
    (0x14b3, 4), (0x14b7, 2), (0x14b9, 2), (0x14bb, 3), (0x14be, 2), (0x14c0, 2), (0x14c2, 4),
    (0x14c6, 4), (0x14ca, 5), (0x14cf, 4), (0x14d3, 4), (0x14d7, 5), (0x14dc, 3), (0x14df, 2),
    (0x14e1, 3), (0x14e4, 5), (0x14e9, 5), (0x14ee, 2), (0x14f0, 3), (0x14f3, 7), (0x14fa, 7),
    (0x1501, 4), (0x1505, 3), (0x1508, 5), (0x150d, 7), (0x1514, 3), (0x1517, 1), (0x1518, 1),
    (0x1519, 2), (0x151b, 2), (0x151d, 2), (0x151f, 2), (0x1521, 1), (0x1522, 8), (0x152a, 8),
    (0x1532, 5), (0x1537, 8), (0x153f, 9), (0x1548, 8), (0x1550, 3), (0x1553, 6), (0x1559, 4),
    (0x155d, 8), (0x1565, 8), (0x156d, 5), (0x1572, 3), (0x1575, 2), (0x1577, 2), (0x1579, 5),
    (0x157e, 5), (0x1583, 4), (0x1587, 2), (0x1589, 2), (0x158b, 4), (0x158f, 4), (0x1593, 5),
    (0x1598, 2), (0x159a, 2), (0x159c, 5), (0x15a1, 2), (0x15a3, 2), (0x15a5, 2), (0x15a7, 5),
    (0x15ac, 2), (0x15ae, 2), (0x15b0, 5), (0x15b5, 4), (0x15b9, 4), (0x15bd, 8), (0x15c5, 3),
    (0x15c8, 6), (0x15ce, 5), (0x15d3, 5), (0x15d8, 5), (0x15dd, 2), (0x15e0, 4), (0x15e4, 4),
    (0x15e8, 8), (0x15f0, 3), (0x15f3, 2), (0x15f5, 4), (0x15f9, 8), (0x1601, 5), (0x1606, 4),
    (0x160a, 6), (0x1610, 2), (0x1612, 6), (0x1618, 4), (0x161c, 5), (0x1621, 6), (0x1627, 4),
    (0x162b, 8), (0x1633, 2), (0x1635, 5), (0x163a, 5), (0x163f, 4), (0x1643, 4), (0x1647, 2),
    (0x1649, 6), (0x164f, 4), (0x1653, 4), (0x1657, 4), (0x165b, 4), (0x165f, 5), (0x1664, 6),
    (0x166a, 5), (0x166f, 5), (0x1674, 3), (0x1677, 4), (0x167b, 3), (0x167e, 3), (0x1681, 7),
    (0x1688, 6), (0x168e, 12), (0x169a, 6), (0x16a0, 8), (0x16a8, 5), (0x16ad, 8), (0x16b5, 5),
    (0x16ba, 4), (0x16be, 2), (0x16c0, 5), (0x16c5, 2), (0x16c7, 2), (0x16c9, 5), (0x16ce, 5),
    (0x16d3, 5), (0x16d8, 5), (0x16dd, 5), (0x16e2, 6), (0x16e8, 5), (0x16ed, 5), (0x16f2, 5),
    (0x16f7, 8), (0x16ff, 5), (0x1704, 5), (0x1709, 6), (0x170f, 4), (0x1713, 5), (0x1718, 6),
    (0x171e, 5), (0x1723, 5)]

noncomputable def offsets0 : NatTable :=
  (.node 0x6 (.node 0xd (.node 0x2f (.node 0x68 (.node 0xf1 (.node 0x22d (.node 0x44e (.node 0x8b4
    (.node 0x1120 .nil .nil) .nil) (.node 0xcca (.node 0x1589 .nil .nil) .nil)) (.node 0x6aa
    (.node 0xabd (.node 0x138b .nil .nil) .nil) (.node 0xefd .nil .nil))) (.node 0x320
    (.node 0x57f (.node 0x9b5 (.node 0x1264 .nil .nil) .nil) (.node 0xddd
    (.node 0x16a8 .nil .nil) .nil)) (.node 0x7b3 (.node 0xbd4 (.node 0x1487 .nil .nil) .nil)
    (.node 0x1016 .nil .nil)))) (.node 0x193 (.node 0x2b3 (.node 0x4ed (.node 0x939
    (.node 0x11bf .nil .nil) .nil) (.node 0xd6a (.node 0x160a .nil .nil) .nil)) (.node 0x736
    (.node 0xb41 (.node 0x1411 .nil .nil) .nil) (.node 0xf8c .nil .nil))) (.node 0x3b8
    (.node 0x60f (.node 0xa4b (.node 0x1309 .nil .nil) .nil) (.node 0xe69 .nil .nil)) (.node 0x82e
    (.node 0xc46 (.node 0x14fa .nil .nil) .nil) (.node 0x109a .nil .nil))))) (.node 0xab
    (.node 0x142 (.node 0x26d (.node 0x4a0 (.node 0x902 (.node 0x1171 .nil .nil) .nil)
    (.node 0xd17 (.node 0x15bd .nil .nil) .nil)) (.node 0x6eb (.node 0xafe
    (.node 0x13ca .nil .nil) .nil) (.node 0xf48 .nil .nil))) (.node 0x35c (.node 0x5c1
    (.node 0x9fd (.node 0x12bb .nil .nil) .nil) (.node 0xe1c (.node 0x16f2 .nil .nil) .nil))
    (.node 0x7f1 (.node 0xc10 (.node 0x14be .nil .nil) .nil) (.node 0x1045 .nil .nil))))
    (.node 0x1f3 (.node 0x2f0 (.node 0x538 (.node 0x975 (.node 0x1213 .nil .nil) .nil)
    (.node 0xdad (.node 0x1653 .nil .nil) .nil)) (.node 0x780 (.node 0xb8a
    (.node 0x1455 .nil .nil) .nil) (.node 0xfe0 .nil .nil))) (.node 0x402 (.node 0x657
    (.node 0xa7d (.node 0x1351 .nil .nil) .nil) (.node 0xeae .nil .nil)) (.node 0x875 (.node 0xc93
    (.node 0x1537 .nil .nil) .nil) (.node 0x10d9 .nil .nil)))))) (.node 0x46 (.node 0x88
    (.node 0x113 (.node 0x247 (.node 0x475 (.node 0x8d6 (.node 0x114b .nil .nil) .nil)
    (.node 0xcef (.node 0x15a3 .nil .nil) .nil)) (.node 0x6cb (.node 0xad9
    (.node 0x13a4 .nil .nil) .nil) (.node 0xf20 .nil .nil))) (.node 0x33c (.node 0x5a0
    (.node 0x9db (.node 0x1293 .nil .nil) .nil) (.node 0xe01 (.node 0x16c9 .nil .nil) .nil))
    (.node 0x7d1 (.node 0xbf7 (.node 0x14a2 .nil .nil) .nil) (.node 0x102e .nil .nil))))
    (.node 0x1d7 (.node 0x2d1 (.node 0x517 (.node 0x95a (.node 0x11e4 .nil .nil) .nil)
    (.node 0xd8f (.node 0x1633 .nil .nil) .nil)) (.node 0x763 (.node 0xb6a
    (.node 0x1435 .nil .nil) .nil) (.node 0xfbf .nil .nil))) (.node 0x3db (.node 0x635
    (.node 0xa60 (.node 0x132d .nil .nil) .nil) (.node 0xe8d .nil .nil)) (.node 0x850 (.node 0xc71
    (.node 0x1519 .nil .nil) .nil) (.node 0x10b4 .nil .nil))))) (.node 0xc8 (.node 0x174
    (.node 0x295 (.node 0x4c1 (.node 0x923 (.node 0x1194 .nil .nil) .nil) (.node 0xd41
    (.node 0x15e4 .nil .nil) .nil)) (.node 0x710 (.node 0xb1d (.node 0x13ec .nil .nil) .nil)
    (.node 0xf66 .nil .nil))) (.node 0x389 (.node 0x5ec (.node 0xa30
    (.node 0x12e1 .nil .nil) .nil) (.node 0xe41 (.node 0x171e .nil .nil) .nil)) (.node 0x814
    (.node 0xc2e (.node 0x14dc .nil .nil) .nil) (.node 0x1072 .nil .nil)))) (.node 0x20b
    (.node 0x304 (.node 0x55b (.node 0x995 (.node 0x1238 .nil .nil) .nil) (.node 0xdc6
    (.node 0x1677 .nil .nil) .nil)) (.node 0x796 (.node 0xbb0 (.node 0x1474 .nil .nil) .nil)
    (.node 0xffd .nil .nil))) (.node 0x428 (.node 0x683 (.node 0xa9c
    (.node 0x136f .nil .nil) .nil) (.node 0xeda .nil .nil)) (.node 0x892 (.node 0xcaf
    (.node 0x156d .nil .nil) .nil) (.node 0x10f8 .nil .nil))))))) (.node 0x20 (.node 0x3a
    (.node 0x77 (.node 0x102 (.node 0x23b (.node 0x465 (.node 0x8c8 (.node 0x113c .nil .nil) .nil)
    (.node 0xce1 (.node 0x1598 .nil .nil) .nil)) (.node 0x6bb (.node 0xacb
    (.node 0x1398 .nil .nil) .nil) (.node 0xf0f .nil .nil))) (.node 0x330 (.node 0x58f
    (.node 0x9ca (.node 0x1280 .nil .nil) .nil) (.node 0xdf0 (.node 0x16be .nil .nil) .nil))
    (.node 0x7c3 (.node 0xbe8 (.node 0x1494 .nil .nil) .nil) (.node 0x101e .nil .nil))))
    (.node 0x1bf (.node 0x2c6 (.node 0x506 (.node 0x947 (.node 0x11d5 .nil .nil) .nil)
    (.node 0xd78 (.node 0x161c .nil .nil) .nil)) (.node 0x754 (.node 0xb57
    (.node 0x1427 .nil .nil) .nil) (.node 0xf9e .nil .nil))) (.node 0x3ca (.node 0x621
    (.node 0xa54 (.node 0x131a .nil .nil) .nil) (.node 0xe7a .nil .nil)) (.node 0x83d (.node 0xc58
    (.node 0x150d .nil .nil) .nil) (.node 0x10a8 .nil .nil))))) (.node 0xbc (.node 0x15d
    (.node 0x283 (.node 0x4b0 (.node 0x917 (.node 0x1181 .nil .nil) .nil) (.node 0xd2c
    (.node 0x15d3 .nil .nil) .nil)) (.node 0x6ff (.node 0xb0c (.node 0x13dc .nil .nil) .nil)
    (.node 0xf56 .nil .nil))) (.node 0x372 (.node 0x5d7 (.node 0xa0d
    (.node 0x12ce .nil .nil) .nil) (.node 0xe31 (.node 0x1709 .nil .nil) .nil)) (.node 0x802
    (.node 0xc1e (.node 0x14ca .nil .nil) .nil) (.node 0x1056 .nil .nil)))) (.node 0x200
    (.node 0x2fb (.node 0x54b (.node 0x984 (.node 0x1224 .nil .nil) .nil) (.node 0xdbb
    (.node 0x1664 .nil .nil) .nil)) (.node 0x78a (.node 0xba0 (.node 0x1465 .nil .nil) .nil)
    (.node 0xfed .nil .nil))) (.node 0x418 (.node 0x670 (.node 0xa8f
    (.node 0x1361 .nil .nil) .nil) (.node 0xec7 .nil .nil)) (.node 0x883 (.node 0xca1
    (.node 0x1553 .nil .nil) .nil) (.node 0x10e7 .nil .nil)))))) (.node 0x5b (.node 0x96
    (.node 0x12f (.node 0x25a (.node 0x48c (.node 0x8ec (.node 0x1160 .nil .nil) .nil)
    (.node 0xd03 (.node 0x15ae .nil .nil) .nil)) (.node 0x6da (.node 0xae8
    (.node 0x13b7 .nil .nil) .nil) (.node 0xf30 .nil .nil))) (.node 0x348 (.node 0x5b2
    (.node 0x9ed (.node 0x12a6 .nil .nil) .nil) (.node 0xe0d (.node 0x16dd .nil .nil) .nil))
    (.node 0x7e0 (.node 0xc06 (.node 0x14b3 .nil .nil) .nil) (.node 0x103b .nil .nil))))
    (.node 0x1e5 (.node 0x2e2 (.node 0x527 (.node 0x969 (.node 0x11fb .nil .nil) .nil)
    (.node 0xd9c (.node 0x1643 .nil .nil) .nil)) (.node 0x770 (.node 0xb7c
    (.node 0x1449 .nil .nil) .nil) (.node 0xfcf .nil .nil))) (.node 0x3ef (.node 0x644
    (.node 0xa6c (.node 0x1343 .nil .nil) .nil) (.node 0xe9f .nil .nil)) (.node 0x860 (.node 0xc7e
    (.node 0x1521 .nil .nil) .nil) (.node 0x10c5 .nil .nil))))) (.node 0xd8 (.node 0x185
    (.node 0x2a5 (.node 0x4d5 (.node 0x92f (.node 0x11ae .nil .nil) .nil) (.node 0xd58
    (.node 0x15f5 .nil .nil) .nil)) (.node 0x721 (.node 0xb30 (.node 0x13ff .nil .nil) .nil)
    (.node 0xf7c .nil .nil))) (.node 0x3a4 (.node 0x5fd (.node 0xa3e
    (.node 0x12fa .nil .nil) .nil) (.node 0xe51 .nil .nil)) (.node 0x81f (.node 0xc3b
    (.node 0x14e9 .nil .nil) .nil) (.node 0x1084 .nil .nil)))) (.node 0x21a (.node 0x311
    (.node 0x569 (.node 0x9a6 (.node 0x1251 .nil .nil) .nil) (.node 0xdd0
    (.node 0x1688 .nil .nil) .nil)) (.node 0x7a8 (.node 0xbc4 (.node 0x147f .nil .nil) .nil)
    (.node 0x100b .nil .nil))) (.node 0x43b (.node 0x694 (.node 0xaac
    (.node 0x137d .nil .nil) .nil) (.node 0xee9 .nil .nil)) (.node 0x8a0 (.node 0xcbe
    (.node 0x1579 .nil .nil) .nil) (.node 0x1108 .nil .nil))))))))

noncomputable def offsets1 : NatTable :=
  (.node 0x9 (.node 0x16 (.node 0x37 (.node 0x70 (.node 0xf9 (.node 0x231 (.node 0x459
    (.node 0x8bf (.node 0x112e .nil .nil) .nil) (.node 0xcd3 (.node 0x158f .nil .nil) .nil))
    (.node 0x6b3 (.node 0xac5 (.node 0x1393 .nil .nil) .nil) (.node 0xf08 .nil .nil)))
    (.node 0x329 (.node 0x587 (.node 0x9c1 (.node 0x1271 .nil .nil) .nil) (.node 0xde8
    (.node 0x16b5 .nil .nil) .nil)) (.node 0x7ba (.node 0xbdf (.node 0x148c .nil .nil) .nil)
    (.node 0x101a .nil .nil)))) (.node 0x1a9 (.node 0x2bd (.node 0x4fe (.node 0x93f
    (.node 0x11c7 .nil .nil) .nil) (.node 0xd71 (.node 0x1612 .nil .nil) .nil)) (.node 0x74c
    (.node 0xb49 (.node 0x141b .nil .nil) .nil) (.node 0xf96 .nil .nil))) (.node 0x3c0
    (.node 0x619 (.node 0xa50 (.node 0x1311 .nil .nil) .nil) (.node 0xe74 .nil .nil)) (.node 0x837
    (.node 0xc4f (.node 0x1505 .nil .nil) .nil) (.node 0x10a0 .nil .nil))))) (.node 0xb3
    (.node 0x151 (.node 0x277 (.node 0x4ab (.node 0x910 (.node 0x1179 .nil .nil) .nil)
    (.node 0xd1f (.node 0x15c8 .nil .nil) .nil)) (.node 0x6f7 (.node 0xb07
    (.node 0x13d2 .nil .nil) .nil) (.node 0xf50 .nil .nil))) (.node 0x366 (.node 0x5cd
    (.node 0xa08 (.node 0x12c3 .nil .nil) .nil) (.node 0xe27 (.node 0x16ff .nil .nil) .nil))
    (.node 0x7fa (.node 0xc19 (.node 0x14c2 .nil .nil) .nil) (.node 0x104d .nil .nil))))
    (.node 0x1fb (.node 0x2f5 (.node 0x545 (.node 0x97c (.node 0x121b .nil .nil) .nil)
    (.node 0xdb3 (.node 0x165b .nil .nil) .nil)) (.node 0x785 (.node 0xb99
    (.node 0x145e .nil .nil) .nil) (.node 0xfe9 .nil .nil))) (.node 0x40d (.node 0x667
    (.node 0xa87 (.node 0x135a .nil .nil) .nil) (.node 0xebc .nil .nil)) (.node 0x87d (.node 0xc9a
    (.node 0x1548 .nil .nil) .nil) (.node 0x10e0 .nil .nil)))))) (.node 0x51 (.node 0x8e
    (.node 0x123 (.node 0x252 (.node 0x480 (.node 0x8df (.node 0x1154 .nil .nil) .nil)
    (.node 0xcfc (.node 0x15a7 .nil .nil) .nil)) (.node 0x6d0 (.node 0xae0
    (.node 0x13ad .nil .nil) .nil) (.node 0xf2b .nil .nil))) (.node 0x343 (.node 0x5a7
    (.node 0x9e3 (.node 0x129f .nil .nil) .nil) (.node 0xe08 (.node 0x16d3 .nil .nil) .nil))
    (.node 0x7d7 (.node 0xbff (.node 0x14ab .nil .nil) .nil) (.node 0x1036 .nil .nil))))
    (.node 0x1de (.node 0x2d9 (.node 0x51f (.node 0x962 (.node 0x11ef .nil .nil) .nil)
    (.node 0xd97 (.node 0x163a .nil .nil) .nil)) (.node 0x769 (.node 0xb74
    (.node 0x143f .nil .nil) .nil) (.node 0xfc8 .nil .nil))) (.node 0x3e7 (.node 0x63d
    (.node 0xa66 (.node 0x1337 .nil .nil) .nil) (.node 0xe99 .nil .nil)) (.node 0x85a (.node 0xc77
    (.node 0x151d .nil .nil) .nil) (.node 0x10bc .nil .nil))))) (.node 0xd0 (.node 0x17e
    (.node 0x29b (.node 0x4cc (.node 0x929 (.node 0x11a2 .nil .nil) .nil) (.node 0xd4d
    (.node 0x15f0 .nil .nil) .nil)) (.node 0x719 (.node 0xb23 (.node 0x13f7 .nil .nil) .nil)
    (.node 0xf71 .nil .nil))) (.node 0x399 (.node 0x5f6 (.node 0xa38
    (.node 0x12ed .nil .nil) .nil) (.node 0xe49 .nil .nil)) (.node 0x819 (.node 0xc36
    (.node 0x14e1 .nil .nil) .nil) (.node 0x107a .nil .nil)))) (.node 0x210 (.node 0x309
    (.node 0x562 (.node 0x99c (.node 0x1249 .nil .nil) .nil) (.node 0xdcb
    (.node 0x167e .nil .nil) .nil)) (.node 0x79f (.node 0xbba (.node 0x147a .nil .nil) .nil)
    (.node 0x1006 .nil .nil))) (.node 0x431 (.node 0x68d (.node 0xaa3
    (.node 0x1376 .nil .nil) .nil) (.node 0xee0 .nil .nil)) (.node 0x89b (.node 0xcb7
    (.node 0x1575 .nil .nil) .nil) (.node 0x1100 .nil .nil))))))) (.node 0x28 (.node 0x43
    (.node 0x82 (.node 0x10d (.node 0x243 (.node 0x46d (.node 0x8cd (.node 0x1143 .nil .nil) .nil)
    (.node 0xce8 (.node 0x159c .nil .nil) .nil)) (.node 0x6c1 (.node 0xad1
    (.node 0x139e .nil .nil) .nil) (.node 0xf16 .nil .nil))) (.node 0x338 (.node 0x597
    (.node 0x9d3 (.node 0x1288 .nil .nil) .nil) (.node 0xdf7 (.node 0x16c5 .nil .nil) .nil))
    (.node 0x7cd (.node 0xbee (.node 0x149b .nil .nil) .nil) (.node 0x1023 .nil .nil))))
    (.node 0x1d0 (.node 0x2cd (.node 0x510 (.node 0x952 (.node 0x11da .nil .nil) .nil)
    (.node 0xd86 (.node 0x1627 .nil .nil) .nil)) (.node 0x75c (.node 0xb62
    (.node 0x142e .nil .nil) .nil) (.node 0xfae .nil .nil))) (.node 0x3d0 (.node 0x62a
    (.node 0xa59 (.node 0x1323 .nil .nil) .nil) (.node 0xe86 .nil .nil)) (.node 0x847 (.node 0xc64
    (.node 0x1517 .nil .nil) .nil) (.node 0x10ac .nil .nil))))) (.node 0xc2 (.node 0x164
    (.node 0x28a (.node 0x4b6 (.node 0x91e (.node 0x1190 .nil .nil) .nil) (.node 0xd37
    (.node 0x15dd .nil .nil) .nil)) (.node 0x707 (.node 0xb15 (.node 0x13e4 .nil .nil) .nil)
    (.node 0xf60 .nil .nil))) (.node 0x37d (.node 0x5e1 (.node 0xa1c
    (.node 0x12da .nil .nil) .nil) (.node 0xe39 (.node 0x1713 .nil .nil) .nil)) (.node 0x80b
    (.node 0xc23 (.node 0x14d3 .nil .nil) .nil) (.node 0x1067 .nil .nil)))) (.node 0x206
    (.node 0x300 (.node 0x553 (.node 0x98d (.node 0x122e .nil .nil) .nil) (.node 0xdc0
    (.node 0x166f .nil .nil) .nil)) (.node 0x78f (.node 0xba8 (.node 0x146d .nil .nil) .nil)
    (.node 0xff5 .nil .nil))) (.node 0x420 (.node 0x679 (.node 0xa95
    (.node 0x1368 .nil .nil) .nil) (.node 0xed1 .nil .nil)) (.node 0x88a (.node 0xca9
    (.node 0x155d .nil .nil) .nil) (.node 0x10f2 .nil .nil)))))) (.node 0x65 (.node 0x9d
    (.node 0x137 (.node 0x266 (.node 0x496 (.node 0x8f3 (.node 0x116b .nil .nil) .nil)
    (.node 0xd0a (.node 0x15b5 .nil .nil) .nil)) (.node 0x6e0 (.node 0xaf5
    (.node 0x13c2 .nil .nil) .nil) (.node 0xf38 .nil .nil))) (.node 0x353 (.node 0x5ba
    (.node 0x9f3 (.node 0x12af .nil .nil) .nil) (.node 0xe12 (.node 0x16e8 .nil .nil) .nil))
    (.node 0x7ea (.node 0xc0b (.node 0x14b9 .nil .nil) .nil) (.node 0x1040 .nil .nil))))
    (.node 0x1ec (.node 0x2e8 (.node 0x52e (.node 0x96e (.node 0x1202 .nil .nil) .nil)
    (.node 0xda4 (.node 0x1649 .nil .nil) .nil)) (.node 0x778 (.node 0xb84
    (.node 0x144e .nil .nil) .nil) (.node 0xfd6 .nil .nil))) (.node 0x3f5 (.node 0x64c
    (.node 0xa76 (.node 0x134b .nil .nil) .nil) (.node 0xea7 .nil .nil)) (.node 0x86c (.node 0xc85
    (.node 0x152a .nil .nil) .nil) (.node 0x10cf .nil .nil))))) (.node 0xe1 (.node 0x18c
    (.node 0x2ac (.node 0x4df (.node 0x933 (.node 0x11b3 .nil .nil) .nil) (.node 0xd60
    (.node 0x1601 .nil .nil) .nil)) (.node 0x729 (.node 0xb3a (.node 0x140a .nil .nil) .nil)
    (.node 0xf84 .nil .nil))) (.node 0x3b2 (.node 0x607 (.node 0xa46
    (.node 0x1300 .nil .nil) .nil) (.node 0xe5c .nil .nil)) (.node 0x826 (.node 0xc40
    (.node 0x14f0 .nil .nil) .nil) (.node 0x1090 .nil .nil)))) (.node 0x225 (.node 0x318
    (.node 0x575 (.node 0x9ae (.node 0x125a .nil .nil) .nil) (.node 0xdd5
    (.node 0x169a .nil .nil) .nil)) (.node 0x7ae (.node 0xbca (.node 0x1483 .nil .nil) .nil)
    (.node 0x1011 .nil .nil))) (.node 0x446 (.node 0x69d (.node 0xab4
    (.node 0x1384 .nil .nil) .nil) (.node 0xef0 .nil .nil)) (.node 0x8aa (.node 0xcc3
    (.node 0x1583 .nil .nil) .nil) (.node 0x110f .nil .nil))))))))

noncomputable def offsets2 : NatTable :=
  (.node 0x8 (.node 0x14 (.node 0x34 (.node 0x6c (.node 0xf6 (.node 0x22f (.node 0x453
    (.node 0x8b9 (.node 0x1129 .nil .nil) .nil) (.node 0xcd0 (.node 0x158b .nil .nil) .nil))
    (.node 0x6ae (.node 0xac0 (.node 0x138f .nil .nil) .nil) (.node 0xf02 .nil .nil)))
    (.node 0x323 (.node 0x583 (.node 0x9ba (.node 0x126c .nil .nil) .nil) (.node 0xde0
    (.node 0x16ad .nil .nil) .nil)) (.node 0x7b6 (.node 0xbdc (.node 0x1489 .nil .nil) .nil)
    (.node 0x1018 .nil .nil)))) (.node 0x19e (.node 0x2b9 (.node 0x4f6 (.node 0x93d
    (.node 0x11c3 .nil .nil) .nil) (.node 0xd6e (.node 0x1610 .nil .nil) .nil)) (.node 0x741
    (.node 0xb46 (.node 0x1417 .nil .nil) .nil) (.node 0xf92 .nil .nil))) (.node 0x3bd
    (.node 0x616 (.node 0xa4d (.node 0x130b .nil .nil) .nil) (.node 0xe70 .nil .nil)) (.node 0x832
    (.node 0xc4a (.node 0x1501 .nil .nil) .nil) (.node 0x109e .nil .nil))))) (.node 0xaf
    (.node 0x145 (.node 0x273 (.node 0x4a3 (.node 0x90d (.node 0x1174 .nil .nil) .nil)
    (.node 0xd1b (.node 0x15c5 .nil .nil) .nil)) (.node 0x6f3 (.node 0xb03
    (.node 0x13cc .nil .nil) .nil) (.node 0xf4b .nil .nil))) (.node 0x361 (.node 0x5c6
    (.node 0xa02 (.node 0x12bd .nil .nil) .nil) (.node 0xe22 (.node 0x16f7 .nil .nil) .nil))
    (.node 0x7f7 (.node 0xc13 (.node 0x14c0 .nil .nil) .nil) (.node 0x1049 .nil .nil))))
    (.node 0x1f7 (.node 0x2f3 (.node 0x53e (.node 0x978 (.node 0x1217 .nil .nil) .nil)
    (.node 0xdb0 (.node 0x1657 .nil .nil) .nil)) (.node 0x783 (.node 0xb91
    (.node 0x1459 .nil .nil) .nil) (.node 0xfe6 .nil .nil))) (.node 0x409 (.node 0x65f
    (.node 0xa83 (.node 0x1357 .nil .nil) .nil) (.node 0xeb4 .nil .nil)) (.node 0x879 (.node 0xc97
    (.node 0x153f .nil .nil) .nil) (.node 0x10dd .nil .nil)))))) (.node 0x49 (.node 0x8b
    (.node 0x11b (.node 0x24e (.node 0x47d (.node 0x8d9 (.node 0x1151 .nil .nil) .nil)
    (.node 0xcf5 (.node 0x15a5 .nil .nil) .nil)) (.node 0x6cc (.node 0xadc
    (.node 0x13aa .nil .nil) .nil) (.node 0xf25 .nil .nil))) (.node 0x340 (.node 0x5a4
    (.node 0x9e0 (.node 0x1297 .nil .nil) .nil) (.node 0xe04 (.node 0x16ce .nil .nil) .nil))
    (.node 0x7d3 (.node 0xbfa (.node 0x14a7 .nil .nil) .nil) (.node 0x1031 .nil .nil))))
    (.node 0x1da (.node 0x2d5 (.node 0x51b (.node 0x95f (.node 0x11ea .nil .nil) .nil)
    (.node 0xd92 (.node 0x1635 .nil .nil) .nil)) (.node 0x766 (.node 0xb71
    (.node 0x143b .nil .nil) .nil) (.node 0xfc2 .nil .nil))) (.node 0x3e0 (.node 0x63a
    (.node 0xa62 (.node 0x1332 .nil .nil) .nil) (.node 0xe94 .nil .nil)) (.node 0x855 (.node 0xc74
    (.node 0x151b .nil .nil) .nil) (.node 0x10b7 .nil .nil))))) (.node 0xcc (.node 0x178
    (.node 0x298 (.node 0x4c4 (.node 0x927 (.node 0x1199 .nil .nil) .nil) (.node 0xd49
    (.node 0x15e8 .nil .nil) .nil)) (.node 0x715 (.node 0xb20 (.node 0x13f3 .nil .nil) .nil)
    (.node 0xf6e .nil .nil))) (.node 0x391 (.node 0x5ee (.node 0xa34
    (.node 0x12e9 .nil .nil) .nil) (.node 0xe44 (.node 0x1723 .nil .nil) .nil)) (.node 0x817
    (.node 0xc31 (.node 0x14df .nil .nil) .nil) (.node 0x1077 .nil .nil)))) (.node 0x20d
    (.node 0x306 (.node 0x55f (.node 0x997 (.node 0x1240 .nil .nil) .nil) (.node 0xdc8
    (.node 0x167b .nil .nil) .nil)) (.node 0x799 (.node 0xbb6 (.node 0x1476 .nil .nil) .nil)
    (.node 0x1002 .nil .nil))) (.node 0x42c (.node 0x68a (.node 0xa9f
    (.node 0x1372 .nil .nil) .nil) (.node 0xedd .nil .nil)) (.node 0x898 (.node 0xcb3
    (.node 0x1572 .nil .nil) .nil) (.node 0x10fd .nil .nil))))))) (.node 0x25 (.node 0x41
    (.node 0x7a (.node 0x10a (.node 0x23f (.node 0x46a (.node 0x8cb (.node 0x1140 .nil .nil) .nil)
    (.node 0xce4 (.node 0x159a .nil .nil) .nil)) (.node 0x6bd (.node 0xacd
    (.node 0x139c .nil .nil) .nil) (.node 0xf13 .nil .nil))) (.node 0x334 (.node 0x593
    (.node 0x9ce (.node 0x1282 .nil .nil) .nil) (.node 0xdf3 (.node 0x16c0 .nil .nil) .nil))
    (.node 0x7c9 (.node 0xbea (.node 0x1497 .nil .nil) .nil) (.node 0x1021 .nil .nil))))
    (.node 0x1ca (.node 0x2c9 (.node 0x50d (.node 0x94b (.node 0x11d8 .nil .nil) .nil)
    (.node 0xd7e (.node 0x1621 .nil .nil) .nil)) (.node 0x758 (.node 0xb5f
    (.node 0x142b .nil .nil) .nil) (.node 0xfa6 .nil .nil))) (.node 0x3cd (.node 0x626
    (.node 0xa56 (.node 0x131f .nil .nil) .nil) (.node 0xe7f .nil .nil)) (.node 0x842 (.node 0xc60
    (.node 0x1514 .nil .nil) .nil) (.node 0x10aa .nil .nil))))) (.node 0xc0 (.node 0x160
    (.node 0x287 (.node 0x4b2 (.node 0x91a (.node 0x1186 .nil .nil) .nil) (.node 0xd34
    (.node 0x15d8 .nil .nil) .nil)) (.node 0x702 (.node 0xb11 (.node 0x13e0 .nil .nil) .nil)
    (.node 0xf5b .nil .nil))) (.node 0x37a (.node 0x5de (.node 0xa11
    (.node 0x12d2 .nil .nil) .nil) (.node 0xe36 (.node 0x170f .nil .nil) .nil)) (.node 0x807
    (.node 0xc21 (.node 0x14cf .nil .nil) .nil) (.node 0x105e .nil .nil)))) (.node 0x204
    (.node 0x2fe (.node 0x54f (.node 0x988 (.node 0x1229 .nil .nil) .nil) (.node 0xdbe
    (.node 0x166a .nil .nil) .nil)) (.node 0x78d (.node 0xba3 (.node 0x1468 .nil .nil) .nil)
    (.node 0xff1 .nil .nil))) (.node 0x41d (.node 0x675 (.node 0xa93
    (.node 0x1365 .nil .nil) .nil) (.node 0xecc .nil .nil)) (.node 0x885 (.node 0xca5
    (.node 0x1559 .nil .nil) .nil) (.node 0x10ed .nil .nil)))))) (.node 0x62 (.node 0x9b
    (.node 0x131 (.node 0x262 (.node 0x490 (.node 0x8ef (.node 0x1169 .nil .nil) .nil)
    (.node 0xd07 (.node 0x15b0 .nil .nil) .nil)) (.node 0x6dd (.node 0xaf0
    (.node 0x13bf .nil .nil) .nil) (.node 0xf35 .nil .nil))) (.node 0x34e (.node 0x5b5
    (.node 0x9f0 (.node 0x12ab .nil .nil) .nil) (.node 0xe10 (.node 0x16e2 .nil .nil) .nil))
    (.node 0x7e6 (.node 0xc08 (.node 0x14b7 .nil .nil) .nil) (.node 0x103d .nil .nil))))
    (.node 0x1e9 (.node 0x2e5 (.node 0x52b (.node 0x96b (.node 0x11fd .nil .nil) .nil)
    (.node 0xda0 (.node 0x1647 .nil .nil) .nil)) (.node 0x774 (.node 0xb81
    (.node 0x144c .nil .nil) .nil) (.node 0xfd2 .nil .nil))) (.node 0x3f2 (.node 0x646
    (.node 0xa72 (.node 0x1347 .nil .nil) .nil) (.node 0xea2 .nil .nil)) (.node 0x868 (.node 0xc82
    (.node 0x1522 .nil .nil) .nil) (.node 0x10ca .nil .nil))))) (.node 0xdf (.node 0x189
    (.node 0x2a9 (.node 0x4d9 (.node 0x931 (.node 0x11b1 .nil .nil) .nil) (.node 0xd5d
    (.node 0x15f9 .nil .nil) .nil)) (.node 0x725 (.node 0xb35 (.node 0x1407 .nil .nil) .nil)
    (.node 0xf7f .nil .nil))) (.node 0x3ad (.node 0x600 (.node 0xa42
    (.node 0x12fe .nil .nil) .nil) (.node 0xe54 .nil .nil)) (.node 0x821 (.node 0xc3e
    (.node 0x14ee .nil .nil) .nil) (.node 0x1088 .nil .nil)))) (.node 0x222 (.node 0x314
    (.node 0x56e (.node 0x9ab (.node 0x1254 .nil .nil) .nil) (.node 0xdd2
    (.node 0x168e .nil .nil) .nil)) (.node 0x7ac (.node 0xbc7 (.node 0x1481 .nil .nil) .nil)
    (.node 0x100f .nil .nil))) (.node 0x443 (.node 0x698 (.node 0xab0
    (.node 0x1381 .nil .nil) .nil) (.node 0xeed .nil .nil)) (.node 0x8a4 (.node 0xcc0
    (.node 0x157e .nil .nil) .nil) (.node 0x110b .nil .nil))))))))

noncomputable def offsets3 : NatTable :=
  (.node 0xa (.node 0x19 (.node 0x38 (.node 0x73 (.node 0xfe (.node 0x238 (.node 0x45d
    (.node 0x8c4 (.node 0x1133 .nil .nil) .nil) (.node 0xcd9 (.node 0x1593 .nil .nil) .nil))
    (.node 0x6b5 (.node 0xac8 (.node 0x1396 .nil .nil) .nil) (.node 0xf0b .nil .nil)))
    (.node 0x32d (.node 0x58b (.node 0x9c4 (.node 0x1275 .nil .nil) .nil) (.node 0xdec
    (.node 0x16ba .nil .nil) .nil)) (.node 0x7bd (.node 0xbe5 (.node 0x148e .nil .nil) .nil)
    (.node 0x101c .nil .nil)))) (.node 0x1b4 (.node 0x2c3 (.node 0x500 (.node 0x944
    (.node 0x11cd .nil .nil) .nil) (.node 0xd74 (.node 0x1618 .nil .nil) .nil)) (.node 0x750
    (.node 0xb4f (.node 0x1423 .nil .nil) .nil) (.node 0xf99 .nil .nil))) (.node 0x3c5
    (.node 0x61c (.node 0xa52 (.node 0x1315 .nil .nil) .nil) (.node 0xe77 .nil .nil)) (.node 0x83a
    (.node 0xc53 (.node 0x1508 .nil .nil) .nil) (.node 0x10a5 .nil .nil))))) (.node 0xb8
    (.node 0x156 (.node 0x27f (.node 0x4af (.node 0x913 (.node 0x117c .nil .nil) .nil)
    (.node 0xd23 (.node 0x15ce .nil .nil) .nil)) (.node 0x6f9 (.node 0xb0a
    (.node 0x13d9 .nil .nil) .nil) (.node 0xf53 .nil .nil))) (.node 0x36e (.node 0x5d2
    (.node 0xa0b (.node 0x12c8 .nil .nil) .nil) (.node 0xe2c (.node 0x1704 .nil .nil) .nil))
    (.node 0x7fe (.node 0xc1c (.node 0x14c6 .nil .nil) .nil) (.node 0x1052 .nil .nil))))
    (.node 0x1fe (.node 0x2f9 (.node 0x548 (.node 0x980 (.node 0x121e .nil .nil) .nil)
    (.node 0xdb7 (.node 0x165f .nil .nil) .nil)) (.node 0x787 (.node 0xb9c
    (.node 0x1462 .nil .nil) .nil) (.node 0xfeb .nil .nil))) (.node 0x410 (.node 0x66a
    (.node 0xa8a (.node 0x135d .nil .nil) .nil) (.node 0xec4 .nil .nil)) (.node 0x880 (.node 0xc9e
    (.node 0x1550 .nil .nil) .nil) (.node 0x10e4 .nil .nil)))))) (.node 0x58 (.node 0x93
    (.node 0x127 (.node 0x256 (.node 0x486 (.node 0x8e4 (.node 0x115c .nil .nil) .nil)
    (.node 0xcff (.node 0x15ac .nil .nil) .nil)) (.node 0x6d3 (.node 0xae6
    (.node 0x13b1 .nil .nil) .nil) (.node 0xf2e .nil .nil))) (.node 0x345 (.node 0x5ad
    (.node 0x9e9 (.node 0x12a1 .nil .nil) .nil) (.node 0xe0b (.node 0x16d8 .nil .nil) .nil))
    (.node 0x7da (.node 0xc03 (.node 0x14ae .nil .nil) .nil) (.node 0x1039 .nil .nil))))
    (.node 0x1e1 (.node 0x2de (.node 0x523 (.node 0x966 (.node 0x11f3 .nil .nil) .nil)
    (.node 0xd99 (.node 0x163f .nil .nil) .nil)) (.node 0x76d (.node 0xb79
    (.node 0x1445 .nil .nil) .nil) (.node 0xfcc .nil .nil))) (.node 0x3eb (.node 0x640
    (.node 0xa69 (.node 0x133e .nil .nil) .nil) (.node 0xe9c .nil .nil)) (.node 0x85e (.node 0xc7b
    (.node 0x151f .nil .nil) .nil) (.node 0x10be .nil .nil))))) (.node 0xd4 (.node 0x182
    (.node 0x29f (.node 0x4cf (.node 0x92c (.node 0x11a6 .nil .nil) .nil) (.node 0xd55
    (.node 0x15f3 .nil .nil) .nil)) (.node 0x71d (.node 0xb29 (.node 0x13fb .nil .nil) .nil)
    (.node 0xf78 .nil .nil))) (.node 0x3a1 (.node 0x5f9 (.node 0xa3b
    (.node 0x12f4 .nil .nil) .nil) (.node 0xe4e .nil .nil)) (.node 0x81d (.node 0xc39
    (.node 0x14e4 .nil .nil) .nil) (.node 0x1080 .nil .nil)))) (.node 0x214 (.node 0x30b
    (.node 0x566 (.node 0x9a3 (.node 0x124d .nil .nil) .nil) (.node 0xdcd
    (.node 0x1681 .nil .nil) .nil)) (.node 0x7a5 (.node 0xbc0 (.node 0x147c .nil .nil) .nil)
    (.node 0x1009 .nil .nil))) (.node 0x434 (.node 0x692 (.node 0xaa6
    (.node 0x1379 .nil .nil) .nil) (.node 0xee5 .nil .nil)) (.node 0x89e (.node 0xcbb
    (.node 0x1577 .nil .nil) .nil) (.node 0x1105 .nil .nil))))))) (.node 0x2b (.node 0x44
    (.node 0x84 (.node 0x10f (.node 0x245 (.node 0x472 (.node 0x8d2 (.node 0x1148 .nil .nil) .nil)
    (.node 0xcec (.node 0x15a1 .nil .nil) .nil)) (.node 0x6c8 (.node 0xad4
    (.node 0x13a1 .nil .nil) .nil) (.node 0xf1c .nil .nil))) (.node 0x33a (.node 0x59a
    (.node 0x9d7 (.node 0x128d .nil .nil) .nil) (.node 0xdfd (.node 0x16c7 .nil .nil) .nil))
    (.node 0x7cf (.node 0xbf3 (.node 0x149f .nil .nil) .nil) (.node 0x1029 .nil .nil))))
    (.node 0x1d3 (.node 0x2cf (.node 0x513 (.node 0x955 (.node 0x11e0 .nil .nil) .nil)
    (.node 0xd8c (.node 0x162b .nil .nil) .nil)) (.node 0x75f (.node 0xb65
    (.node 0x1431 .nil .nil) .nil) (.node 0xfb6 .nil .nil))) (.node 0x3d8 (.node 0x62d
    (.node 0xa5c (.node 0x132b .nil .nil) .nil) (.node 0xe8a .nil .nil)) (.node 0x84c (.node 0xc6b
    (.node 0x1518 .nil .nil) .nil) (.node 0x10b1 .nil .nil))))) (.node 0xc5 (.node 0x16c
    (.node 0x290 (.node 0x4bc (.node 0x921 (.node 0x1192 .nil .nil) .nil) (.node 0xd3d
    (.node 0x15e0 .nil .nil) .nil)) (.node 0x70d (.node 0xb18 (.node 0x13e6 .nil .nil) .nil)
    (.node 0xf63 .nil .nil))) (.node 0x385 (.node 0x5e4 (.node 0xa27
    (.node 0x12dc .nil .nil) .nil) (.node 0xe3c (.node 0x1718 .nil .nil) .nil)) (.node 0x80e
    (.node 0xc29 (.node 0x14d7 .nil .nil) .nil) (.node 0x106f .nil .nil)))) (.node 0x209
    (.node 0x302 (.node 0x557 (.node 0x992 (.node 0x1233 .nil .nil) .nil) (.node 0xdc3
    (.node 0x1674 .nil .nil) .nil)) (.node 0x792 (.node 0xbab (.node 0x1471 .nil .nil) .nil)
    (.node 0xffa .nil .nil))) (.node 0x423 (.node 0x67c (.node 0xa99
    (.node 0x136b .nil .nil) .nil) (.node 0xed7 .nil .nil)) (.node 0x88e (.node 0xcac
    (.node 0x1565 .nil .nil) .nil) (.node 0x10f5 .nil .nil)))))) (.node 0x66 (.node 0xa3
    (.node 0x13e (.node 0x26a (.node 0x49c (.node 0x8f7 (.node 0x116e .nil .nil) .nil)
    (.node 0xd10 (.node 0x15b9 .nil .nil) .nil)) (.node 0x6e8 (.node 0xaf9
    (.node 0x13c6 .nil .nil) .nil) (.node 0xf40 .nil .nil))) (.node 0x358 (.node 0x5be
    (.node 0x9f7 (.node 0x12b6 .nil .nil) .nil) (.node 0xe14 (.node 0x16ed .nil .nil) .nil))
    (.node 0x7ee (.node 0xc0e (.node 0x14bb .nil .nil) .nil) (.node 0x1042 .nil .nil))))
    (.node 0x1ef (.node 0x2ec (.node 0x533 (.node 0x970 (.node 0x120a .nil .nil) .nil)
    (.node 0xda9 (.node 0x164f .nil .nil) .nil)) (.node 0x77c (.node 0xb87
    (.node 0x1452 .nil .nil) .nil) (.node 0xfdc .nil .nil))) (.node 0x3fd (.node 0x654
    (.node 0xa7a (.node 0x134d .nil .nil) .nil) (.node 0xea9 .nil .nil)) (.node 0x870 (.node 0xc90
    (.node 0x1532 .nil .nil) .nil) (.node 0x10d4 .nil .nil))))) (.node 0xe9 (.node 0x190
    (.node 0x2af (.node 0x4e4 (.node 0x937 (.node 0x11b7 .nil .nil) .nil) (.node 0xd64
    (.node 0x1606 .nil .nil) .nil)) (.node 0x72b (.node 0xb3e (.node 0x140e .nil .nil) .nil)
    (.node 0xf87 .nil .nil))) (.node 0x3b5 (.node 0x60a (.node 0xa49
    (.node 0x1305 .nil .nil) .nil) (.node 0xe64 .nil .nil)) (.node 0x82c (.node 0xc42
    (.node 0x14f3 .nil .nil) .nil) (.node 0x1094 .nil .nil)))) (.node 0x229 (.node 0x31c
    (.node 0x57c (.node 0x9b3 (.node 0x125f .nil .nil) .nil) (.node 0xdd7
    (.node 0x16a0 .nil .nil) .nil)) (.node 0x7b0 (.node 0xbce (.node 0x1485 .nil .nil) .nil)
    (.node 0x1014 .nil .nil))) (.node 0x44b (.node 0x6a5 (.node 0xab9
    (.node 0x1387 .nil .nil) .nil) (.node 0xef7 .nil .nil)) (.node 0x8b0 (.node 0xcc6
    (.node 0x1587 .nil .nil) .nil) (.node 0x1118 .nil .nil))))))))

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2, bytes3, bytes4, bytes5].flatten
  instrs := instrs0 ++ instrs1 ++ instrs2
  relocs := [⟨0x8f, .plt32, "memcpy", (-4)⟩, ⟨0x25e, .pc32, ".rodata", 1856⟩,
    ⟨0x27b, .pc32, ".rodata", 1948⟩, ⟨0x3c1, .plt32, "quantize", (-4)⟩,
    ⟨0x3fe, .plt32, "matmul", (-4)⟩, ⟨0x424, .plt32, "matmul", (-4)⟩,
    ⟨0x447, .plt32, "matmul", (-4)⟩, ⟨0x461, .pc32, ".rodata", 1948⟩,
    ⟨0x4a7, .pc32, ".rodata", 1860⟩, ⟨0x4bd, .plt32, "powf", (-4)⟩,
    ⟨0x4e0, .plt32, "sincosf", (-4)⟩, ⟨0x60b, .plt32, "memcpy", (-4)⟩,
    ⟨0x61d, .plt32, "memcpy", (-4)⟩, ⟨0x8b5, .plt32, "expf", (-4)⟩, ⟨0x94e, .pc32, ".rodata", 1948⟩,
    ⟨0x9af, .plt32, "memset", (-4)⟩, ⟨0xb7d, .plt32, "quantize", (-4)⟩,
    ⟨0xba4, .plt32, "matmul", (-4)⟩, ⟨0xd30, .pc32, ".rodata", 1856⟩,
    ⟨0xd45, .pc32, ".rodata", 1948⟩, ⟨0xe45, .plt32, "quantize", (-4)⟩,
    ⟨0xe7b, .plt32, "matmul", (-4)⟩, ⟨0xea3, .plt32, "matmul", (-4)⟩,
    ⟨0xec0, .pc32, ".rodata", 1948⟩, ⟨0xef3, .pc32, ".rodata", 1180⟩, ⟨0xefe, .plt32, "expf", (-4)⟩,
    ⟨0xf57, .plt32, "quantize", (-4)⟩, ⟨0xf80, .plt32, "matmul", (-4)⟩,
    ⟨0x10cb, .plt32, "memset", (-4)⟩, ⟨0x112a, .plt32, "sqrtf", (-4)⟩,
    ⟨0x11aa, .pc32, ".rodata", 1856⟩, ⟨0x11bb, .pc32, ".rodata", 1948⟩,
    ⟨0x1206, .pc32, ".rodata", 1856⟩, ⟨0x122a, .plt32, "sqrtf", (-4)⟩,
    ⟨0x123c, .pc32, ".rodata", 1856⟩, ⟨0x1260, .plt32, "sqrtf", (-4)⟩,
    ⟨0x1268, .pc32, ".rodata", 1948⟩, ⟨0x1403, .pc32, ".rodata", 1856⟩,
    ⟨0x141f, .pc32, ".rodata", 1948⟩, ⟨0x14e5, .plt32, "quantize", (-4)⟩,
    ⟨0x1509, .plt32, "matmul", (-4)⟩, ⟨0x15c1, .pc32, ".rodata", 1856⟩,
    ⟨0x15d4, .plt32, "sqrtf", (-4)⟩, ⟨0x15ec, .pc32, ".rodata", 1856⟩,
    ⟨0x15fd, .pc32, ".rodata", 1948⟩, ⟨0x16e9, .plt32, "sqrtf", (-4)⟩,
    ⟨0x16fb, .pc32, ".rodata", 1948⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 offsets0 offsets1) (.node 0x4 offsets2 offsets3))
  firsts := (.node 0x0 (.node 0xe (.node 0x2a (.node 0x59 (.node 0x93 (.node 0xfe (.node 0x1e1
    (.node 0x33e .nil .nil) (.node 0x475 .nil .nil)) (.node 0x293 (.node 0x3fb .nil .nil)
    (.node 0x521 .nil .nil))) (.node 0x183 (.node 0x23e (.node 0x3ae .nil .nil)
    (.node 0x4db .nil .nil)) (.node 0x2dd (.node 0x43f .nil .nil) .nil))) (.node 0xba (.node 0x147
    (.node 0x209 (.node 0x379 .nil .nil) (.node 0x4aa .nil .nil)) (.node 0x2ba
    (.node 0x422 .nil .nil) (.node 0x54e .nil .nil))) (.node 0x1be (.node 0x264
    (.node 0x3d3 .nil .nil) (.node 0x50a .nil .nil)) (.node 0x316 (.node 0x45b .nil .nil) .nil))))
    (.node 0x81 (.node 0xa2 (.node 0x11e (.node 0x1f4 (.node 0x359 .nil .nil)
    (.node 0x497 .nil .nil)) (.node 0x2a6 (.node 0x415 .nil .nil) (.node 0x536 .nil .nil)))
    (.node 0x197 (.node 0x24f (.node 0x3c1 .nil .nil) (.node 0x4f8 .nil .nil)) (.node 0x2fc
    (.node 0x44b .nil .nil) .nil))) (.node 0xdc (.node 0x15f (.node 0x221 (.node 0x394 .nil .nil)
    (.node 0x4c2 .nil .nil)) (.node 0x2cc (.node 0x433 .nil .nil) .nil)) (.node 0x1d2 (.node 0x27d
    (.node 0x3e6 .nil .nil) (.node 0x516 .nil .nil)) (.node 0x326
    (.node 0x468 .nil .nil) .nil))))) (.node 0x3e (.node 0x73 (.node 0x9b (.node 0x10f
    (.node 0x1eb (.node 0x34d .nil .nil) (.node 0x488 .nil .nil)) (.node 0x29b
    (.node 0x408 .nil .nil) (.node 0x529 .nil .nil))) (.node 0x194 (.node 0x247
    (.node 0x3b4 .nil .nil) (.node 0x4ec .nil .nil)) (.node 0x2e7 (.node 0x444 .nil .nil) .nil)))
    (.node 0xca (.node 0x14c (.node 0x217 (.node 0x38b .nil .nil) (.node 0x4b8 .nil .nil))
    (.node 0x2c2 (.node 0x42c .nil .nil) .nil)) (.node 0x1cd (.node 0x275 (.node 0x3df .nil .nil)
    (.node 0x512 .nil .nil)) (.node 0x31f (.node 0x460 .nil .nil) .nil)))) (.node 0x8a (.node 0xb1
    (.node 0x12f (.node 0x200 (.node 0x36d .nil .nil) (.node 0x4a3 .nil .nil)) (.node 0x2b5
    (.node 0x41d .nil .nil) (.node 0x545 .nil .nil))) (.node 0x1b1 (.node 0x257
    (.node 0x3cb .nil .nil) (.node 0x503 .nil .nil)) (.node 0x308 (.node 0x450 .nil .nil) .nil)))
    (.node 0xef (.node 0x16d (.node 0x22e (.node 0x3a0 .nil .nil) (.node 0x4d0 .nil .nil))
    (.node 0x2d5 (.node 0x437 .nil .nil) .nil)) (.node 0x1dc (.node 0x28a (.node 0x3ef .nil .nil)
    (.node 0x51c .nil .nil)) (.node 0x335 (.node 0x46c .nil .nil) .nil)))))) (.node 0x1c
    (.node 0x2e (.node 0x65 (.node 0x96 (.node 0x101 (.node 0x1e7 (.node 0x34b .nil .nil)
    (.node 0x483 .nil .nil)) (.node 0x29a (.node 0x401 .nil .nil) (.node 0x528 .nil .nil)))
    (.node 0x193 (.node 0x243 (.node 0x3b0 .nil .nil) (.node 0x4e3 .nil .nil)) (.node 0x2e2
    (.node 0x443 .nil .nil) .nil))) (.node 0xc6 (.node 0x14a (.node 0x211 (.node 0x380 .nil .nil)
    (.node 0x4b0 .nil .nil)) (.node 0x2bf (.node 0x425 .nil .nil) (.node 0x556 .nil .nil)))
    (.node 0x1c7 (.node 0x268 (.node 0x3da .nil .nil) (.node 0x50d .nil .nil)) (.node 0x319
    (.node 0x45e .nil .nil) .nil)))) (.node 0x87 (.node 0xa9 (.node 0x122 (.node 0x1fb
    (.node 0x364 .nil .nil) (.node 0x4a0 .nil .nil)) (.node 0x2ac (.node 0x418 .nil .nil)
    (.node 0x542 .nil .nil))) (.node 0x1a2 (.node 0x251 (.node 0x3c5 .nil .nil)
    (.node 0x4fc .nil .nil)) (.node 0x300 (.node 0x44f .nil .nil) .nil))) (.node 0xe2 (.node 0x163
    (.node 0x22c (.node 0x39d .nil .nil) (.node 0x4cd .nil .nil)) (.node 0x2d1
    (.node 0x435 .nil .nil) .nil)) (.node 0x1d9 (.node 0x284 (.node 0x3ed .nil .nil)
    (.node 0x51b .nil .nil)) (.node 0x32d (.node 0x46b .nil .nil) .nil))))) (.node 0x4d
    (.node 0x78 (.node 0xa0 (.node 0x117 (.node 0x1ee (.node 0x353 .nil .nil)
    (.node 0x491 .nil .nil)) (.node 0x2a2 (.node 0x40d .nil .nil) (.node 0x52e .nil .nil)))
    (.node 0x196 (.node 0x24a (.node 0x3bb .nil .nil) (.node 0x4f4 .nil .nil)) (.node 0x2ee
    (.node 0x44a .nil .nil) .nil))) (.node 0xce (.node 0x156 (.node 0x21d (.node 0x38d .nil .nil)
    (.node 0x4be .nil .nil)) (.node 0x2c5 (.node 0x42d .nil .nil) .nil)) (.node 0x1d0 (.node 0x277
    (.node 0x3e2 .nil .nil) (.node 0x514 .nil .nil)) (.node 0x324 (.node 0x467 .nil .nil) .nil))))
    (.node 0x90 (.node 0xb7 (.node 0x13b (.node 0x205 (.node 0x370 .nil .nil)
    (.node 0x4a8 .nil .nil)) (.node 0x2b8 (.node 0x41e .nil .nil) (.node 0x548 .nil .nil)))
    (.node 0x1b5 (.node 0x25f (.node 0x3ce .nil .nil) (.node 0x506 .nil .nil)) (.node 0x30e
    (.node 0x456 .nil .nil) .nil))) (.node 0xf7 (.node 0x173 (.node 0x234 (.node 0x3a9 .nil .nil)
    (.node 0x4d5 .nil .nil)) (.node 0x2db (.node 0x43d .nil .nil) .nil)) (.node 0x1de (.node 0x28c
    (.node 0x3f4 .nil .nil) (.node 0x520 .nil .nil)) (.node 0x33a
    (.node 0x470 .nil .nil) .nil)))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2]
    (.node [1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 1, 1, 2, 1] (.node [2, 2, 4, 1]
    (.node [2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (.node [2, 2, 1] (.node [4, 2, 1]
    (.node [2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 3, 2, 2, 2, 3, 1, 2, 1] .nil .nil)
    (.node [2, 2, 3, 3, 2, 2, 3, 2, 2, 2, 3, 3, 2, 1] .nil .nil)) (.node [2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 1, 1, 1, 3] .nil .nil) (.node [2, 3, 3, 1, 2, 2, 1] .nil .nil)))
    (.node [2, 2, 2, 2, 2, 3, 2, 3, 2, 2, 2, 2, 2, 2, 4, 1] (.node [4, 2, 2, 2, 1]
    (.node [3, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 2, 3] .nil .nil)) (.node [2, 2, 2, 3, 1]
    (.node [2, 2, 3, 0] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 3, 2, 2, 3, 1, 2, 1]
    (.node [2, 4, 1] (.node [2, 2, 2, 2, 2, 1, 1, 1] (.node [2, 2, 2, 2, 2, 1, 3] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2] .nil .nil)) (.node [2, 2, 2, 3, 1] (.node [2, 2, 2] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 3, 0] .nil .nil))) (.node [2, 2, 2, 2, 2, 3, 3, 4, 1]
    (.node [2, 2, 2, 1] (.node [2, 1, 2, 2, 2, 4, 1] .nil .nil) (.node [2, 2, 0] .nil .nil))
    (.node [3, 2, 3] (.node [2, 2, 0] .nil .nil) .nil)))) (.node [2, 2, 3, 3, 4, 1]
    (.node [2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 4, 1] (.node [2, 1, 2, 1, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 3] .nil .nil)
    (.node [2, 3, 3, 3, 3, 2, 2, 4, 1] .nil .nil)) (.node [2, 2, 2, 1, 2, 3]
    (.node [2, 2, 0] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 1, 3, 1, 1, 1, 0] .nil .nil)))
    (.node [2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (.node [3, 1] (.node [2, 2, 2, 1] .nil .nil)
    (.node [2, 2, 2, 0] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 2, 2, 0] .nil .nil) .nil)))
    (.node [2, 2, 2, 1, 2, 3] (.node [2, 2, 2, 3] (.node [2, 2, 2, 2, 2, 2, 2, 3, 1, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] .nil .nil)
    (.node [2, 2, 2, 2, 3, 2, 2, 3, 1, 2, 1] .nil .nil)) (.node [2, 2, 2, 2, 1]
    (.node [1, 3] .nil .nil) .nil)) (.node [3, 2, 2, 2, 1, 2, 1] (.node [2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 1, 3] .nil .nil) (.node [3, 2, 3, 4, 1] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 0] .nil .nil) .nil)))))
    (.node [2, 1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 4, 1] (.node [2, 2, 2, 2, 1]
    (.node [2, 2, 2, 3, 1] (.node [2, 2, 2, 2, 3, 3, 3, 3] (.node [2, 2, 1]
    (.node [2, 2, 3, 2, 3, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 3, 3, 4, 1] .nil .nil))
    (.node [2, 1, 2, 2, 2, 4, 1] (.node [4, 2, 2, 2, 1] .nil .nil)
    (.node [2, 2, 2, 4, 1] .nil .nil))) (.node [3, 1] (.node [2, 2, 1]
    (.node [2, 2, 3, 1, 2, 2, 1] .nil .nil) (.node [2, 1, 2, 2, 1, 2, 4, 1] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 3, 1, 2, 2, 1] .nil .nil) .nil))) (.node [2, 3, 3, 1]
    (.node [2, 2, 2, 1, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2, 1] (.node [2, 2] .nil .nil)
    (.node [2, 2, 2, 2, 2, 1] .nil .nil)) (.node [2, 2, 2] (.node [0] .nil .nil) .nil))
    (.node [2, 4, 1] (.node [2, 2] (.node [2, 2, 0] .nil .nil) (.node [1, 3] .nil .nil))
    (.node [2, 2, 2, 3, 1] (.node [2, 3, 3, 1, 2, 2, 1] .nil .nil) .nil))))
    (.node [3, 2, 3, 2, 4, 1] (.node [2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 2] (.node [2, 1, 3, 2, 1] (.node [4, 2, 1] .nil .nil)
    (.node [2, 2, 2, 3, 1] .nil .nil)) (.node [4, 2, 1] (.node [3] .nil .nil)
    (.node [2, 2, 0] .nil .nil))) (.node [2, 2, 2, 1] (.node [2, 2, 3, 3, 1, 2, 2, 1]
    (.node [2, 2, 2] .nil .nil) (.node [2, 2, 0] .nil .nil)) (.node [2, 2, 3, 3, 4, 1]
    (.node [2, 3, 1, 2, 2, 1] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 2, 2, 3]
    (.node [1, 2, 2, 1, 2, 1] (.node [2, 2, 2, 2, 3, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil) (.node [2, 2, 3, 3, 1] .nil .nil))
    (.node [2, 2, 3, 1, 2, 1] (.node [2, 3, 3, 2, 4, 1] .nil .nil) .nil)) (.node [3, 1]
    (.node [2, 1] (.node [2, 2, 2, 4, 1] .nil .nil) (.node [2, 2, 3, 1] .nil .nil))
    (.node [2, 2, 2, 2, 1] (.node [2, 2, 3, 1] .nil .nil) .nil))))))
    (.node [2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1]
    (.node [2, 2, 3, 3, 2, 2, 3, 2, 2, 2, 3, 3, 2, 1] (.node [2, 2, 2, 3, 1]
    (.node [2, 2, 1, 2, 3, 2, 2, 2, 1, 1, 2, 3, 1, 1] (.node [2, 4, 2, 1] (.node [2, 2] .nil .nil)
    (.node [2, 2, 2, 3, 1] .nil .nil)) (.node [1] (.node [2, 2, 3, 2, 1, 2, 1] .nil .nil)
    (.node [0] .nil .nil))) (.node [2] (.node [2, 2, 2, 2] (.node [2, 2, 2, 2] .nil .nil)
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 3] .nil .nil)) (.node [2, 3, 2, 2, 1]
    (.node [2] .nil .nil) .nil))) (.node [2, 2, 2, 2] (.node [2, 2] (.node [2, 2, 3, 1, 2, 1]
    (.node [2, 2, 3, 3, 2, 2, 3, 3, 1, 2, 1] .nil .nil)
    (.node [2, 2, 3, 3, 1, 2, 2, 1] .nil .nil)) (.node [3, 2, 1]
    (.node [2, 3, 3, 1, 2, 2, 1] .nil .nil) (.node [2, 1, 0] .nil .nil)))
    (.node [2, 2, 2, 2, 3, 3] (.node [2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 1, 2, 1]
    (.node [1, 2, 2, 3, 1] .nil .nil) (.node [3, 2, 3, 4, 1] .nil .nil)) (.node [2, 2, 2, 2, 3, 1]
    (.node [2, 2] .nil .nil) .nil)))) (.node [2, 3, 3] (.node [2, 2, 3, 3, 1, 2, 2, 1]
    (.node [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 1, 0] (.node [2, 3, 1, 2, 3]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] .nil .nil) (.node [3, 2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [3, 2, 3, 4, 1] .nil .nil)
    (.node [2, 2, 0] .nil .nil))) (.node [2, 2, 2, 3, 3, 2, 2, 2, 2, 2, 3, 3, 3, 2, 1]
    (.node [2, 2, 2, 1, 1, 1] (.node [2, 2, 3, 1, 2, 1] .nil .nil)
    (.node [2, 2, 2, 2, 3, 3, 0] .nil .nil)) (.node [2, 2, 2, 2, 3, 3, 4, 1]
    (.node [2] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 3]
    (.node [2, 2, 2, 1, 2, 2, 2, 1, 4, 1] (.node [2, 2] (.node [4, 2, 1] .nil .nil)
    (.node [2, 2, 2] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 0] .nil .nil) .nil))
    (.node [2, 4, 1] (.node [2, 2, 2, 2, 3, 1] (.node [2, 0] .nil .nil) (.node [3] .nil .nil))
    (.node [2, 2, 3, 3, 1, 2, 2, 1] (.node [2] .nil .nil) .nil)))))
    (.node [2, 2, 2, 1, 1, 2, 2, 3, 1, 1, 3, 1] (.node [2, 2, 2, 2, 2, 3, 3, 4, 1] (.node [3, 1]
    (.node [2, 2, 2, 2, 3, 3, 3] (.node [2, 2, 3, 2, 2, 1] (.node [2, 2, 2, 1, 2, 3] .nil .nil)
    (.node [2, 2, 3, 3, 4, 1] .nil .nil)) (.node [2, 2, 2, 2]
    (.node [2, 2, 2, 2, 2, 2, 2, 0] .nil .nil) (.node [2, 2, 3, 2, 2, 2, 1, 0] .nil .nil)))
    (.node [1] (.node [2, 2, 2, 3, 1] (.node [2, 2, 2, 2, 2, 1] .nil .nil)
    (.node [1, 2, 1, 0] .nil .nil)) (.node [2, 2, 3, 3, 2, 2, 3, 2, 2, 2, 3, 3, 2, 1]
    (.node [0] .nil .nil) .nil))) (.node [2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1]
    (.node [2, 2, 1, 2, 2, 2, 2, 2, 3] (.node [2, 2, 2, 1] (.node [2, 2, 2, 1, 2, 2, 3] .nil .nil)
    (.node [2, 2, 2, 1] .nil .nil)) (.node [2, 2, 3, 1, 2, 2, 1]
    (.node [2, 3, 3, 2, 4, 1] .nil .nil) .nil)) (.node [2, 3] (.node [2, 2, 2, 3, 3, 1]
    (.node [2, 2, 2, 0] .nil .nil) (.node [2, 0] .nil .nil)) (.node [3, 1]
    (.node [0] .nil .nil) .nil)))) (.node [3, 2, 3] (.node [2, 2, 1]
    (.node [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2, 1] (.node [3, 2, 2, 1]
    (.node [2, 2, 2, 1, 2, 1, 2, 2, 2] .nil .nil) (.node [3, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 3, 2, 1] .nil .nil) (.node [1, 1, 1, 1, 1, 3] .nil .nil)))
    (.node [2, 2, 2, 2, 3, 2, 3, 4, 1] (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 3, 1] .nil .nil)
    (.node [2, 2, 2, 0] .nil .nil)) (.node [2, 3, 3, 2, 3, 3, 4, 1]
    (.node [2, 3, 2, 2, 1] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 2, 3]
    (.node [2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1] (.node [2, 2, 2, 2, 1, 2, 2, 1, 2, 3]
    (.node [2, 2, 2, 3, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 3] .nil .nil)) (.node [2, 2]
    (.node [1, 3] .nil .nil) .nil)) (.node [2, 2, 0] (.node [2, 3, 3, 1, 2, 2, 1]
    (.node [1, 2, 2, 1, 2, 1, 2] .nil .nil) (.node [2] .nil .nil)) (.node [2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2] .nil .nil) .nil)))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fefc (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0f718 (.node 0x6dff81fd40fffa
    (.node 0x6dff81ff40ff3a (.node 0x6dff81ffc05dfa (.node 0x6dff81fe407dd6
    (.node 0x6dff81fe407f3f .nil .nil) (.node 0x6dff81fcc0ff7f .nil .nil)) (.node 0x6dff81ffc07f7f
    (.node 0x6dff81ff40ffff .nil .nil) (.node 0x6dff81ff407f1b .nil .nil)))
    (.node 0x6dff81ffc0c3de (.node 0x6dff81ffc0f579 (.node 0x6dff81ff40fffa .nil .nil)
    (.node 0x6dff81ffc0fe30 .nil .nil)) (.node 0x6dff81ff40ffdb
    (.node 0x6dff81fdc07d3a .nil .nil) .nil))) (.node 0x6dff81fe40fffb (.node 0x6dff81ffc0fffa
    (.node 0x6dff81fe407e38 (.node 0x6dff81f740ffff .nil .nil) (.node 0x6dff81f5407f1a .nil .nil))
    (.node 0x6dff81ff40ffda (.node 0x6dff81ff407f3a .nil .nil)
    (.node 0x6dff81f9c0f03a .nil .nil))) (.node 0x6dff81ff40fffd (.node 0x6dff81ffc07bff
    (.node 0x6dff81ffc0ff7a .nil .nil) (.node 0x6dff81fe40ffba .nil .nil)) (.node 0x6dff81fdc07f3a
    (.node 0x6dff81ff40fff8 .nil .nil) .nil)))) (.node 0x6dff81ff40fffe (.node 0x6dff81f640ffb8
    (.node 0x6dff818640fffa (.node 0x6dff81ff407fff (.node 0x6dff81ffc0de11 .nil .nil)
    (.node 0x6dff81fec0ffff .nil .nil)) (.node 0x6dff81ffc07f3b (.node 0x6dff81ff407e38 .nil .nil)
    (.node 0x6dff81ffc0eaba .nil .nil))) (.node 0x6dff81ab40ffb8 (.node 0x6dff81fe407f3f
    (.node 0x6dff81ff40fffd .nil .nil) (.node 0x6dff81fe407f38 .nil .nil)) (.node 0x6dff81ff40fffe
    (.node 0x6dff81fd40ffd2 .nil .nil) .nil))) (.node 0x6dff81ffc0ff1b (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81fe407e3f (.node 0x6dff81ffc0fe30 .nil .nil) (.node 0x6dff81fd407f3f .nil .nil))
    (.node 0x6dff81ff40ffd8 (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc07f7f (.node 0x6dff81ffc0ffba .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x6dff81f6407fb8 (.node 0x6dff81ffc07f32 .nil .nil) .nil))))) (.node 0x6dff81ffc0fafe
    (.node 0x6dff81ff40fffa (.node 0x6dff81ff40ffba (.node 0x6dff81ff40fffa
    (.node 0x6dff81ff407f7b (.node 0x6dff81ffc07f3b .nil .nil) (.node 0x6dff81fec0ff79 .nil .nil))
    (.node 0x6dff81ffc07f7a (.node 0x6dff81fd40f7ff .nil .nil)
    (.node 0x6dff81ffc0ff50 .nil .nil))) (.node 0x6dff81ff40fff8 (.node 0x6dff81fd407f3f
    (.node 0x6dff81f740ff7f .nil .nil) (.node 0x6dff81ffc0ff18 .nil .nil)) (.node 0x6dff81fd40fffa
    (.node 0x6dff81ff40ff7b .nil .nil) .nil))) (.node 0x6dff81ffc0ef7a (.node 0x6dff81ffc05f32
    (.node 0x6dff81ffc07e38 (.node 0x6dff81ffc07d1b .nil .nil) (.node 0x6dff81ffc07f1a .nil .nil))
    (.node 0x6dff81f740ffdc (.node 0x6dff81ffc07f3b .nil .nil) .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc07f7f (.node 0x6dff81ff40ff78 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x6dff81ff407fba (.node 0x6dff81ff40ef3f .nil .nil) .nil)))) (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0ff3a (.node 0x6dff819e40fffa (.node 0x6dff81fdc0ffff
    (.node 0x6dff81ffc0ddff .nil .nil) (.node 0x6dff81ff407f3a .nil .nil)) (.node 0x6dff81ffc0fdfa
    (.node 0x6dff81fdc07f3a .nil .nil) (.node 0x6dff81fd407f3a .nil .nil)))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81df407f7f (.node 0x6dff81ff40ff7e .nil .nil)
    (.node 0x6dff81fe40ffdc .nil .nil)) (.node 0x6dff81fec0ffff
    (.node 0x6dff81ff40ffdb .nil .nil) .nil))) (.node 0x6dff81ffc0fe19 (.node 0x6dff81ffc07f70
    (.node 0x6dff81ff407e3c (.node 0x6dff81fb40d65a .nil .nil) (.node 0x6dff81ffc07f1b .nil .nil))
    (.node 0x6dff81fe40ffdf (.node 0x6dff81ff40ffff .nil .nil) .nil)) (.node 0x6dff81ff40fff8
    (.node 0x6dff81ff407f3f (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81fec07f3a .nil .nil))
    (.node 0x6dff81ffc07f38 (.node 0x6dff81fec0ff5a .nil .nil) .nil)))))) (.node 0x6dff81ffc0fffa
    (.node 0x6dff81ffc0c850 (.node 0x6dff81fd40ffff (.node 0x6dff81ff40ffba
    (.node 0x6dff81fd405ffa (.node 0x6dff81fe407ffe (.node 0x6dff81ffc07f3f .nil .nil)
    (.node 0x6dff81ffc0ff7e .nil .nil)) (.node 0x6dff81ffc07f7a (.node 0x6dff81fec0fffe .nil .nil)
    (.node 0x6dff81ffc07f1b .nil .nil))) (.node 0x6dff81ff40ff78 (.node 0x6dff81fd407e3a
    (.node 0x6dff81f740fffa .nil .nil) (.node 0x6dff81ffc00fde .nil .nil)) (.node 0x6dff81ff40ffd2
    (.node 0x6dff81ff40ff7a .nil .nil) .nil))) (.node 0x6dff81ffc0fff8 (.node 0x6dff81ffc01d3a
    (.node 0x6dff81ff407e3d (.node 0x6dff81f6c0ffff .nil .nil) (.node 0x6dff81f7407f1f .nil .nil))
    (.node 0x6dff81ff40ffd8 (.node 0x6dff81ff407f3b .nil .nil)
    (.node 0x6dff81ffc07f1b .nil .nil))) (.node 0x6dff81ff40fffb (.node 0x6dff81fe407fff
    (.node 0x6dff81ff40ebfb .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ff407f3a
    (.node 0x6dff81ff40ff3a .nil .nil) .nil)))) (.node 0x6dff81ff40ffff (.node 0x6dff81f740ff3f
    (.node 0x6dff819e40fffa (.node 0x6dff81ff40ffff (.node 0x6dff81ffc07e39 .nil .nil)
    (.node 0x6dff81fec07f3a .nil .nil)) (.node 0x6dff81ffc0fe38 (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81fec0ff78 .nil .nil))) (.node 0x6dff81ab40ffff (.node 0x6dff81de407f3f
    (.node 0x6dff81fe40ff7f .nil .nil) (.node 0x6dff81ff40fffa .nil .nil)) (.node 0x6dff81ff40fff9
    (.node 0x6dff81ff40ffda .nil .nil) .nil))) (.node 0x6dff81ffc05e31 (.node 0x6dff81ffc0fc72
    (.node 0x6dff81ff407e3e (.node 0x6dff81ffc0fd5a .nil .nil) (.node 0x6dff81ffc07f3b .nil .nil))
    (.node 0x6dff81ff40ffdb (.node 0x6dff81fdc07d3a .nil .nil) .nil)) (.node 0x6dff81ffc0fffe
    (.node 0x6dff81fd407f3f (.node 0x6dff81ffc07d7a .nil .nil) (.node 0x6dff81fec07f3a .nil .nil))
    (.node 0x6dff81f7407f3f (.node 0x6dff81fec0ffd2 .nil .nil) .nil))))) (.node 0x6dff81ff40fafe
    (.node 0x6dff81ff40ff7c (.node 0x6dff81fe40ffba (.node 0x6dff81fec0ff3f
    (.node 0x6dff81ff407fff (.node 0x6dff81ffc07f3b .nil .nil) (.node 0x6dff81fec0ffff .nil .nil))
    (.node 0x6dff81ffc02dbb (.node 0x6dff81ff40f978 .nil .nil)
    (.node 0x6dff81fec0fd5a .nil .nil))) (.node 0x6dff81ab40ffb8 (.node 0x6dff81ff407f3f
    (.node 0x6dff81ffc0ff7a .nil .nil) (.node 0x6dff81ffc0ff9b .nil .nil)) (.node 0x6dff81fd40ffff
    (.node 0x6dff81ffc0ff7a .nil .nil) .nil))) (.node 0x6dff81ffc0ef3a (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ff407e3d (.node 0x6dff81ffc05f3b .nil .nil) (.node 0x6dff81ffc07f9f .nil .nil))
    (.node 0x6dff81f740ffdd (.node 0x6dff81ff40ffff .nil .nil) .nil)) (.node 0x6dff81ff40fffe
    (.node 0x6dff81ffc07f7f (.node 0x6dff81fe407b3f .nil .nil) (.node 0x6dff81fec07d3a .nil .nil))
    (.node 0x6dff81fe407fb8 (.node 0x6dff81ffc0ef3a .nil .nil) .nil)))) (.node 0x6dff81fdc0ff3a
    (.node 0x6dff81ffc0fffb (.node 0x6dff81df40fffa (.node 0x6dff81ff40fc30
    (.node 0x6dff81f540dff6 .nil .nil) (.node 0x6dff81fd407f3a .nil .nil)) (.node 0x6dff81ff40ffda
    (.node 0x6dff81fdc07f3a .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x6dff81ff40fff9 (.node 0x6dff81ffc07f3f (.node 0x6dff81ff40ff7e .nil .nil)
    (.node 0x6dff81fe40fff8 .nil .nil)) (.node 0x6dff81ff40ffff
    (.node 0x6dff81ff40ffd2 .nil .nil) .nil))) (.node 0x6dff81ffc0fe39 (.node 0x6dff81ffc07f78
    (.node 0x6dff81ffc07e39 (.node 0x6dff81ff40fffa .nil .nil) (.node 0x6dff81ffc07f1b .nil .nil))
    (.node 0x6dff81ff40ffdf (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ff40fff8
    (.node 0x6dff81ff407f7f (.node 0x6dff81ff40ffff .nil .nil) (.node 0x6dff81ff407f1a .nil .nil))
    (.node 0x6dff81ffc07f3b (.node 0x6dff81fcc0ff7b .nil .nil) .nil)))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b232 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1366) (addRaxImm32Effect (π.pc code 1366) 0xb0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1366) (fun s => s.RIP = (π.pc code 1366)) (addRaxImm32Effect (π.pc code 1366) 0xb0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 1367) (ForAllInputs (DataStorePre (π.pc code 1367) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 1367) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1367) 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 206, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b231 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1358) (movR64M64Effect (π.pc code 1358) 10 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1358) (ForAllInputs (DataLoadPre (π.pc code 1358) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1358) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1358) 10 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1359) (movR64M64Effect (π.pc code 1359) 8 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1359) (ForAllInputs (DataLoadPre (π.pc code 1359) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 1359) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1359) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1360) (movssXmmM32Effect (π.pc code 1360) 8 2 (.rip (π.rel32 code 46))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1360) (ForAllInputs (DataLoadPre (π.pc code 1360) (fun s => AddrMode.addr (.rip (π.rel32 code 46)) s ((π.pc code 1360) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1360) 8 2 (.rip (π.rel32 code 46))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 1361) (movR32M32Effect (π.pc code 1361) 11 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 1361) (ForAllInputs (DataLoadPre (π.pc code 1361) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 1361) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1361) 11 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 1362) (movR32M32Effect (π.pc code 1362) 9 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1362) (ForAllInputs (DataLoadPre (π.pc code 1362) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 1362) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1362) 9 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 1363) (movssXmmM32Effect (π.pc code 1363) 6 3 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.xmm 3)) [.gpr 4] []) (.reg (.xmm 3))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1363) (ForAllInputs (DataLoadPre (π.pc code 1363) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 1363) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1363) 6 3 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 1364) (divssXmmXmmEffect (π.pc code 1364) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 23, 39]
    (.letOp (n := 68) (.out (π.pc code 1364) (divssXmmXmmEffect (π.pc code 1364) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[59, 23, 39]
    (.letOp (n := 69) (.exec (π.pc code 1364) (FpMasked (fun s => s.RIP = (π.pc code 1364))) (divssXmmXmmEffect (π.pc code 1364) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[59, 23, 39]
    (.terminate (.br ⟨.local 15, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 57), (9, 63), (10, 55), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 68), (26, 65), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b230 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1352) (ForAllInputs (DataStorePre (π.pc code 1352) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 1352) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 1352) 9 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 56) (.exec (π.pc code 1353) (ForAllInputs (DataStorePre (π.pc code 1353) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 1353) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 1353) 11 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 11, .gpr 4] [])) #v[11, 4]
    (.letOp (n := 57) (.exec (π.pc code 1354) (ForAllInputs (DataStorePre (π.pc code 1354) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 1354) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1354) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 58) (.exec (π.pc code 1355) (ForAllInputs (DataStorePre (π.pc code 1355) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1355) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1355) 10 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 59) (.exec (π.pc code 1356) (ForAllInputs (DataStorePre (π.pc code 1356) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 1356) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 1356) 6 3 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.xmm 3, .gpr 4] [])) #v[26, 4]
    (.letOp (n := 60) (.out (π.pc code 1357) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1358)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 1357) (ForAllInputs (DataPushPre (π.pc code 1357))) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1358)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 1358⟩) #v[]
    (.terminate (.call ⟨.fn "sqrtf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 231, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b229 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1349) (xorR32R32Effect (π.pc code 1349) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1349) (fun s => s.RIP = (π.pc code 1349)) (xorR32R32Effect (π.pc code 1349) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1350) (xorR32R32Effect (π.pc code 1350) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1350) (fun s => s.RIP = (π.pc code 1350)) (xorR32R32Effect (π.pc code 1350) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 203, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b228 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1346) (pxorXmmXmmEffect (π.pc code 1346) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 1346) (fun s => s.RIP = (π.pc code 1346)) (pxorXmmXmmEffect (π.pc code 1346) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 1347) (xorR32R32Effect (π.pc code 1347) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1347) (fun s => s.RIP = (π.pc code 1347)) (xorR32R32Effect (π.pc code 1347) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 193, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b227 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1334) (movR64R64Effect (π.pc code 1334) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1334) (fun s => s.RIP = (π.pc code 1334)) (movR64R64Effect (π.pc code 1334) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1335) (pxorXmmXmmEffect (π.pc code 1335) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3] []) (.reg (.xmm 3))) #v[26, 26]
    (.letOp (n := 58) (.exec (π.pc code 1335) (fun s => s.RIP = (π.pc code 1335)) (pxorXmmXmmEffect (π.pc code 1335) 4 3 3) (Reg.operands [.xmm 3, .xmm 3] [])) #v[26, 26]
    (.letOp (n := 59) (.out (π.pc code 1336) (xorR32R32Effect (π.pc code 1336) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1336) (fun s => s.RIP = (π.pc code 1336)) (xorR32R32Effect (π.pc code 1336) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 1337) (xorR32R32Effect (π.pc code 1337) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 1337) (fun s => s.RIP = (π.pc code 1337)) (xorR32R32Effect (π.pc code 1337) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 1338) (leaR64Effect (π.pc code 1338) 7 (.base 7 (.d32 0xb0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 1338) (fun s => s.RIP = (π.pc code 1338)) (leaR64Effect (π.pc code 1338) 7 (.base 7 (.d32 0xb0))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 1339) (addRaxImm32Effect (π.pc code 1339) 0xc0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 1339) (fun s => s.RIP = (π.pc code 1339)) (addRaxImm32Effect (π.pc code 1339) 0xc0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 1340) (ForAllInputs (DataStorePre (π.pc code 1340) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 1340) + BitVec.ofNat 64 12)) 8)) (movM64Imm32Effect (π.pc code 1340) (.sib 4 none 0 (.d32 0xb0)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.out (π.pc code 1341) (cvtsi2ssXmmM32Effect (π.pc code 1341) 6 3 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[57, 39, 4]
    (.letOp (n := 69) (.out (π.pc code 1341) (cvtsi2ssXmmM32Effect (π.pc code 1341) 6 3 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .mxcsr, .gpr 4] []) (.reg (.xmm 3))) #v[57, 39, 4]
    (.letOp (n := 70) (.exec (π.pc code 1341) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1341) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1341) + BitVec.ofNat 64 6)) 4))) (cvtsi2ssXmmM32Effect (π.pc code 1341) 6 3 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.xmm 3, .mxcsr, .gpr 4] [])) #v[57, 39, 4]
    (.letOp (n := 71) (.exec (π.pc code 1342) (ForAllInputs (DataStorePre (π.pc code 1342) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 1342) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 1342) 8 (.sib 4 none 0 (.d8 0x2c)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 1343) (ForAllInputs (DataStorePre (π.pc code 1343) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 1343) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1343) 7 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 73) (.exec (π.pc code 1344) (ForAllInputs (DataStorePre (π.pc code 1344) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s ((π.pc code 1344) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 1344) 0 (.sib 4 none 0 (.d32 0xe0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[65, 4]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 65), (1, 1), (3, 3), (4, 4), (5, 5), (7, 63), (8, 59), (9, 9), (10, 61), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 69), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b226 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1326) (movR32M32LowEffect (π.pc code 1326) 0 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1326) (ForAllInputs (DataLoadPre (π.pc code 1326) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1326) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1326) 0 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1327) (pxorXmmXmmEffect (π.pc code 1327) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3] []) (.reg (.xmm 3))) #v[26, 26]
    (.letOp (n := 58) (.exec (π.pc code 1327) (fun s => s.RIP = (π.pc code 1327)) (pxorXmmXmmEffect (π.pc code 1327) 4 3 3) (Reg.operands [.xmm 3, .xmm 3] [])) #v[26, 26]
    (.letOp (n := 59) (.out (π.pc code 1328) (cvtsi2ssXmmR32Effect (π.pc code 1328) 4 3 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .gpr 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 1328) (cvtsi2ssXmmR32Effect (π.pc code 1328) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .gpr 0, .mxcsr] []) (.reg (.xmm 3))) #v[57, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 1328) (FpMasked (fun s => s.RIP = (π.pc code 1328))) (cvtsi2ssXmmR32Effect (π.pc code 1328) 4 3 0) (Reg.operands [.xmm 3, .gpr 0, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 1329) (leaR32Effect (π.pc code 1329) 4 9 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 0] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 1329) (fun s => s.RIP = (π.pc code 1329)) (leaR32Effect (π.pc code 1329) 4 9 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 1330) (movR64M64Effect (π.pc code 1330) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 1330) (ForAllInputs (DataLoadPre (π.pc code 1330) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1330) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1330) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 1331) (addRaxImm32Effect (π.pc code 1331) 0xb0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 1331) (fun s => s.RIP = (π.pc code 1331)) (addRaxImm32Effect (π.pc code 1331) 0xb0) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 1332) (ForAllInputs (DataStorePre (π.pc code 1332) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 1332) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1332) 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[66, 4]
    (.terminate (.br ⟨.local 189, RegMap.args [(0, 66), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 62), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 60), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b225 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1321) (movR64M64Effect (π.pc code 1321) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1321) (ForAllInputs (DataLoadPre (π.pc code 1321) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1321) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1321) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1322) (movR32M32LowEffect (π.pc code 1322) 1 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1322) (ForAllInputs (DataLoadPre (π.pc code 1322) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1322) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1322) 1 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1323) (movR64M64Effect (π.pc code 1323) 3 (.base 0 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 1323) (ForAllInputs (DataLoadPre (π.pc code 1323) (fun s => AddrMode.addr (.base 0 (.d8 0x78)) s ((π.pc code 1323) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 1323) 3 (.base 0 (.d8 0x78))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 1324) (testR32R32Effect (π.pc code 1324) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 62) (.out (π.pc code 1324) (testR32R32Effect (π.pc code 1324) 2 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 1324) (testR32R32Effect (π.pc code 1324) 2 1 1) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 1] []) (.flag .OF)) #v[57, 57]
    (.letOp (n := 64) (.exec (π.pc code 1324) (fun s => s.RIP = (π.pc code 1324)) (testR32R32Effect (π.pc code 1324) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[57, 57]
    (.letOp (n := 65) (.pure (condOp 14)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 232, RegMap.args [(0, 55), (1, 57), (3, 59), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 226, RegMap.args [(0, 55), (1, 57), (3, 59), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b224 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 206, RegMap.args (entryMap (live 224)) 55⟩)

@[cfg_block] noncomputable def b223 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1313) (movssXmmM32Effect (π.pc code 1313) 6 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1313) (ForAllInputs (DataLoadPre (π.pc code 1313) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1313) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1313) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 1314) (mulssXmmXmmEffect (π.pc code 1314) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 1314) (mulssXmmXmmEffect (π.pc code 1314) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 59) (.exec (π.pc code 1314) (FpMasked (fun s => s.RIP = (π.pc code 1314))) (mulssXmmXmmEffect (π.pc code 1314) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 1315) (mulssXmmM32Effect (π.pc code 1315) 5 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[58, 57, 3, 0]
    (.letOp (n := 61) (.out (π.pc code 1315) (mulssXmmM32Effect (π.pc code 1315) 5 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[58, 57, 3, 0]
    (.letOp (n := 62) (.exec (π.pc code 1315) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1315) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1315) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 1315) 5 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 3, .gpr 0] [])) #v[58, 57, 3, 0]
    (.letOp (n := 63) (.exec (π.pc code 1316) (ForAllInputs (DataStorePre (π.pc code 1316) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1316) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 1316) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[61, 14, 0]
    (.letOp (n := 64) (.out (π.pc code 1317) (addR64Imm8Effect (π.pc code 1317) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 65) (.exec (π.pc code 1317) (fun s => s.RIP = (π.pc code 1317)) (addR64Imm8Effect (π.pc code 1317) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 66) (.out (π.pc code 1318) (cmpMREffect (π.pc code 1318) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[64, 4]
    (.letOp (n := 67) (.exec (π.pc code 1318) (ForAllInputs (DataLoadPre (π.pc code 1318) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s ((π.pc code 1318) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 1318) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 223, RegMap.args [(0, 64), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 224, RegMap.args [(0, 64), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b222 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1312) (xorR32R32Effect (π.pc code 1312) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1312) (fun s => s.RIP = (π.pc code 1312)) (xorR32R32Effect (π.pc code 1312) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 223, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b221 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1308) (movssXmmM32Effect (π.pc code 1308) 8 1 (.rip (π.rel32 code 44))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1308) (ForAllInputs (DataLoadPre (π.pc code 1308) (fun s => AddrMode.addr (.rip (π.rel32 code 44)) s ((π.pc code 1308) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1308) 8 1 (.rip (π.rel32 code 44))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1309) (cmpMImm8Effect (π.pc code 1309) 5 32 (.sib 4 none 0 (.d8 0x5c)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1309) (ForAllInputs (DataLoadPre (π.pc code 1309) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1309) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 1309) 5 32 (.sib 4 none 0 (.d8 0x5c)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1310) (divssXmmXmmEffect (π.pc code 1310) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 1310) (divssXmmXmmEffect (π.pc code 1310) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 61) (.exec (π.pc code 1310) (FpMasked (fun s => s.RIP = (π.pc code 1310))) (divssXmmXmmEffect (π.pc code 1310) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 62) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 62) ⟨.local 197, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 222, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b220 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1307) (sqrtssXmmXmmEffect (π.pc code 1307) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 1307) (sqrtssXmmXmmEffect (π.pc code 1307) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 1307) (FpMasked (fun s => s.RIP = (π.pc code 1307))) (sqrtssXmmXmmEffect (π.pc code 1307) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.terminate (.br ⟨.local 221, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b219 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1302) (divssXmmXmmEffect (π.pc code 1302) 4 0 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[23, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 1302) (divssXmmXmmEffect (π.pc code 1302) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.xmm 0))) #v[23, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 1302) (FpMasked (fun s => s.RIP = (π.pc code 1302))) (divssXmmXmmEffect (π.pc code 1302) 4 0 3) (Reg.operands [.xmm 0, .xmm 3, .mxcsr] [])) #v[23, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 1303) (pxorXmmXmmEffect (π.pc code 1303) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 59) (.exec (π.pc code 1303) (fun s => s.RIP = (π.pc code 1303)) (pxorXmmXmmEffect (π.pc code 1303) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 60) (.out (π.pc code 1304) (addssXmmM32Effect (π.pc code 1304) 8 0 (.rip (π.rel32 code 43))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 55]
    (.letOp (n := 61) (.out (π.pc code 1304) (addssXmmM32Effect (π.pc code 1304) 8 0 (.rip (π.rel32 code 43))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 55]
    (.letOp (n := 62) (.exec (π.pc code 1304) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1304) (fun s => AddrMode.addr (.rip (π.rel32 code 43)) s ((π.pc code 1304) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 1304) 8 0 (.rip (π.rel32 code 43))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[56, 55]
    (.letOp (n := 63) (.out (π.pc code 1305) (ucomissXmmXmmEffect (π.pc code 1305) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 61, 60]
    (.letOp (n := 64) (.out (π.pc code 1305) (ucomissXmmXmmEffect (π.pc code 1305) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[58, 61, 60]
    (.letOp (n := 65) (.out (π.pc code 1305) (ucomissXmmXmmEffect (π.pc code 1305) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[58, 61, 60]
    (.letOp (n := 66) (.exec (π.pc code 1305) (FpMasked (fun s => s.RIP = (π.pc code 1305))) (ucomissXmmXmmEffect (π.pc code 1305) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[58, 61, 60]
    (.letOp (n := 67) (.pure (condOp 7)) #v[64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 217, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 220, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b218 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1300) (movR32M32Effect (π.pc code 1300) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1300) (ForAllInputs (DataLoadPre (π.pc code 1300) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1300) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1300) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 221, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b217 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1298) (ForAllInputs (DataStorePre (π.pc code 1298) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1298) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 1298) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 56) (.out (π.pc code 1299) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1300)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 1299) (ForAllInputs (DataPushPre (π.pc code 1299))) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1300)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 1300⟩) #v[]
    (.terminate (.call ⟨.fn "sqrtf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 218, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b216 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1293) (divssXmmXmmEffect (π.pc code 1293) 4 0 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[23, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 1293) (divssXmmXmmEffect (π.pc code 1293) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.xmm 0))) #v[23, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 1293) (FpMasked (fun s => s.RIP = (π.pc code 1293))) (divssXmmXmmEffect (π.pc code 1293) 4 0 3) (Reg.operands [.xmm 0, .xmm 3, .mxcsr] [])) #v[23, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 1294) (pxorXmmXmmEffect (π.pc code 1294) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 59) (.exec (π.pc code 1294) (fun s => s.RIP = (π.pc code 1294)) (pxorXmmXmmEffect (π.pc code 1294) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 60) (.out (π.pc code 1295) (addssXmmM32Effect (π.pc code 1295) 8 0 (.rip (π.rel32 code 41))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 55]
    (.letOp (n := 61) (.out (π.pc code 1295) (addssXmmM32Effect (π.pc code 1295) 8 0 (.rip (π.rel32 code 41))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 55]
    (.letOp (n := 62) (.exec (π.pc code 1295) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1295) (fun s => AddrMode.addr (.rip (π.rel32 code 41)) s ((π.pc code 1295) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 1295) 8 0 (.rip (π.rel32 code 41))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[56, 55]
    (.letOp (n := 63) (.out (π.pc code 1296) (ucomissXmmXmmEffect (π.pc code 1296) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 61, 60]
    (.letOp (n := 64) (.out (π.pc code 1296) (ucomissXmmXmmEffect (π.pc code 1296) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[58, 61, 60]
    (.letOp (n := 65) (.out (π.pc code 1296) (ucomissXmmXmmEffect (π.pc code 1296) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[58, 61, 60]
    (.letOp (n := 66) (.exec (π.pc code 1296) (FpMasked (fun s => s.RIP = (π.pc code 1296))) (ucomissXmmXmmEffect (π.pc code 1296) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[58, 61, 60]
    (.letOp (n := 67) (.pure (condOp 6)) #v[64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 196, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 217, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b215 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1290) (xorR32R32Effect (π.pc code 1290) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1290) (fun s => s.RIP = (π.pc code 1290)) (xorR32R32Effect (π.pc code 1290) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1291) (xorR32R32Effect (π.pc code 1291) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1291) (fun s => s.RIP = (π.pc code 1291)) (xorR32R32Effect (π.pc code 1291) 2 6 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b214 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1286) (movR32R32Effect (π.pc code 1286) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1286) (fun s => s.RIP = (π.pc code 1286)) (movR32R32Effect (π.pc code 1286) 2 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1287) (xorR32R32Effect (π.pc code 1287) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1287) (fun s => s.RIP = (π.pc code 1287)) (xorR32R32Effect (π.pc code 1287) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 1288) (xorR32R32Effect (π.pc code 1288) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1288) (fun s => s.RIP = (π.pc code 1288)) (xorR32R32Effect (π.pc code 1288) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 148, RegMap.args [(0, 59), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b213 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1283) (xorR32R32Effect (π.pc code 1283) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1283) (fun s => s.RIP = (π.pc code 1283)) (xorR32R32Effect (π.pc code 1283) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1284) (xorR32R32Effect (π.pc code 1284) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1284) (fun s => s.RIP = (π.pc code 1284)) (xorR32R32Effect (π.pc code 1284) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 109, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b212 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1276) (movssXmmM32Effect (π.pc code 1276) 5 0 (.base 14 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14] []) (.reg (.xmm 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 1276) (ForAllInputs (DataLoadPre (π.pc code 1276) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 1276) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 1276) 5 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 1277) (pxorXmmXmmEffect (π.pc code 1277) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 1277) (fun s => s.RIP = (π.pc code 1277)) (pxorXmmXmmEffect (π.pc code 1277) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 59) (.out (π.pc code 1278) (xorR32R32Effect (π.pc code 1278) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1278) (fun s => s.RIP = (π.pc code 1278)) (xorR32R32Effect (π.pc code 1278) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 1279) (xorR32R32Effect (π.pc code 1279) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 1279) (fun s => s.RIP = (π.pc code 1279)) (xorR32R32Effect (π.pc code 1279) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 1280) (mulssXmmXmmEffect (π.pc code 1280) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 64) (.out (π.pc code 1280) (mulssXmmXmmEffect (π.pc code 1280) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 65) (.exec (π.pc code 1280) (FpMasked (fun s => s.RIP = (π.pc code 1280))) (mulssXmmXmmEffect (π.pc code 1280) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 66) (.out (π.pc code 1281) (addssXmmXmmEffect (π.pc code 1281) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[64, 57, 63]
    (.letOp (n := 67) (.out (π.pc code 1281) (addssXmmXmmEffect (π.pc code 1281) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[64, 57, 63]
    (.letOp (n := 68) (.exec (π.pc code 1281) (FpMasked (fun s => s.RIP = (π.pc code 1281))) (addssXmmXmmEffect (π.pc code 1281) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[64, 57, 63]
    (.terminate (.br ⟨.local 117, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b211 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1272) (movR32R32Effect (π.pc code 1272) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 1272) (fun s => s.RIP = (π.pc code 1272)) (movR32R32Effect (π.pc code 1272) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 1273) (xorR32R32Effect (π.pc code 1273) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1273) (fun s => s.RIP = (π.pc code 1273)) (xorR32R32Effect (π.pc code 1273) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 1274) (xorR32R32Effect (π.pc code 1274) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1274) (fun s => s.RIP = (π.pc code 1274)) (xorR32R32Effect (π.pc code 1274) 2 1 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 127, RegMap.args [(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b210 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1268) (ForAllInputs (DataStorePre (π.pc code 1268) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 1268) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 1268) 0 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 1269) (leaR64Effect (π.pc code 1269) 0 (.abs (some 7) 2 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 1269) (fun s => s.RIP = (π.pc code 1269)) (leaR64Effect (π.pc code 1269) 0 (.abs (some 7) 2 0x0)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1270) (ForAllInputs (DataStorePre (π.pc code 1270) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((π.pc code 1270) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 1270) 0 (.sib 4 none 0 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[56, 4]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 56), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b209 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1260) (movR64M64Effect (π.pc code 1260) 1 (.sib 4 none 0 (.d32 0xd8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1260) (ForAllInputs (DataLoadPre (π.pc code 1260) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s ((π.pc code 1260) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1260) 1 (.sib 4 none 0 (.d32 0xd8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 1261) (ForAllInputs (DataRmwPre (π.pc code 1261) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 1261) + BitVec.ofNat 64 8)) 8)) (addMREffect (π.pc code 1261) 8 64 1 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 1262) (movR64M64Effect (π.pc code 1262) 1 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 1262) (ForAllInputs (DataLoadPre (π.pc code 1262) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1262) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1262) 1 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 1263) (movR64M64Effect (π.pc code 1263) 7 (.sib 4 none 0 (.d32 0xb8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 1263) (ForAllInputs (DataLoadPre (π.pc code 1263) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 1263) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1263) 7 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 1264) (ForAllInputs (DataRmwPre (π.pc code 1264) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 1264) + BitVec.ofNat 64 9)) 8)) (addMImm8Effect (π.pc code 1264) 9 64 (.sib 4 none 0 (.d32 0xb0)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 1265) (movR64M64Effect (π.pc code 1265) 0 (.sib 4 none 0 (.d32 0xb0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1265) (ForAllInputs (DataLoadPre (π.pc code 1265) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 1265) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1265) 0 (.sib 4 none 0 (.d32 0xb0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 1266) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[63, 58]
    (.letOp (n := 66) (.out (π.pc code 1266) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 1] []) (.flag .SF)) #v[63, 58]
    (.letOp (n := 67) (.out (π.pc code 1266) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 1] []) (.flag .OF)) #v[63, 58]
    (.letOp (n := 68) (.exec (π.pc code 1266) (ForAllInputs (DataLoadPre (π.pc code 1266) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 1266) + BitVec.ofNat 64 3)) 4)) (cmpMREffect (π.pc code 1266) 3 32 0 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 1] [])) #v[63, 58]
    (.letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 206, RegMap.args [(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 210, RegMap.args [(0, 63), (1, 58), (3, 3), (4, 4), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b208 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1251) (addR64Imm32Effect (π.pc code 1251) 4 0x138) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1251) (fun s => s.RIP = (π.pc code 1251)) (addR64Imm32Effect (π.pc code 1251) 4 0x138) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1252) (movR64R64Effect (π.pc code 1252) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 1252) (fun s => s.RIP = (π.pc code 1252)) (movR64R64Effect (π.pc code 1252) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 1253) (popR64Effect (π.pc code 1253) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 1253) (popR64Effect (π.pc code 1253) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 1253) (ForAllInputs (DataPopPre (π.pc code 1253))) (popR64Effect (π.pc code 1253) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 1254) (popR64Effect (π.pc code 1254) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 1254) (popR64Effect (π.pc code 1254) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 1254) (ForAllInputs (DataPopPre (π.pc code 1254))) (popR64Effect (π.pc code 1254) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 1255) (popR64Effect (π.pc code 1255) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 1255) (popR64Effect (π.pc code 1255) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 1255) (ForAllInputs (DataPopPre (π.pc code 1255))) (popR64Effect (π.pc code 1255) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 1256) (popR64Effect (π.pc code 1256) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 1256) (popR64Effect (π.pc code 1256) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 1256) (ForAllInputs (DataPopPre (π.pc code 1256))) (popR64Effect (π.pc code 1256) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 1257) (popR64Effect (π.pc code 1257) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 1257) (popR64Effect (π.pc code 1257) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 1257) (ForAllInputs (DataPopPre (π.pc code 1257))) (popR64Effect (π.pc code 1257) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 1258) (popR64Effect (π.pc code 1258) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 1258) (popR64Effect (π.pc code 1258) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 1258) (ForAllInputs (DataPopPre (π.pc code 1258))) (popR64Effect (π.pc code 1258) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 1259) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 1259) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 1259) (ForAllInputs (DataRetPre (π.pc code 1259))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b207 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1243) (movR64M64Effect (π.pc code 1243) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1243) (ForAllInputs (DataLoadPre (π.pc code 1243) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1243) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1243) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1244) (movR32R32Effect (π.pc code 1244) 2 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1244) (fun s => s.RIP = (π.pc code 1244)) (movR32R32Effect (π.pc code 1244) 2 1 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 1245) (movR64R64Effect (π.pc code 1245) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 1245) (fun s => s.RIP = (π.pc code 1245)) (movR64R64Effect (π.pc code 1245) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 1246) (movR64M64Effect (π.pc code 1246) 3 (.base 0 (.d32 0xf0))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1246) (ForAllInputs (DataLoadPre (π.pc code 1246) (fun s => AddrMode.addr (.base 0 (.d32 0xf0)) s ((π.pc code 1246) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1246) 3 (.base 0 (.d32 0xf0))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 1247) (movR64M64Effect (π.pc code 1247) 2 (.base 0 (.d32 0x80))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 1247) (ForAllInputs (DataLoadPre (π.pc code 1247) (fun s => AddrMode.addr (.base 0 (.d32 0x80)) s ((π.pc code 1247) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1247) 2 (.base 0 (.d32 0x80))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 1248) (movR32M32Effect (π.pc code 1248) 8 (.base 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 1248) (ForAllInputs (DataLoadPre (π.pc code 1248) (fun s => AddrMode.addr (.base 0 (.d8 0x14)) s ((π.pc code 1248) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 1248) 8 (.base 0 (.d8 0x14))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 67) (.out (π.pc code 1249) (movR64R64Effect (π.pc code 1249) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 1249) (fun s => s.RIP = (π.pc code 1249)) (movR64R64Effect (π.pc code 1249) 7 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 69) (.out (π.pc code 1250) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 1251)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 1250) (ForAllInputs (DataPushPre (π.pc code 1250))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 1251)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 1251⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 55), (1, 57), (2, 63), (3, 61), (4, 69), (5, 5), (6, 59), (7, 67), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 208, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b206 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1237) (movR32M32LowEffect (π.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1237) (ForAllInputs (DataLoadPre (π.pc code 1237) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1237) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1237) 5 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1238) (movR64M64Effect (π.pc code 1238) 15 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1238) (ForAllInputs (DataLoadPre (π.pc code 1238) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 1238) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1238) 15 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1239) (movR64R64Effect (π.pc code 1239) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 1239) (fun s => s.RIP = (π.pc code 1239)) (movR64R64Effect (π.pc code 1239) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 1240) (movR32R32Effect (π.pc code 1240) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1240) (fun s => s.RIP = (π.pc code 1240)) (movR32R32Effect (π.pc code 1240) 2 2 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 1241) (movR64R64Effect (π.pc code 1241) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 1241) (fun s => s.RIP = (π.pc code 1241)) (movR64R64Effect (π.pc code 1241) 7 15) (Reg.operands [.gpr 15] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 1242) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 1243)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1242) (ForAllInputs (DataPushPre (π.pc code 1242))) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 1243)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 1243⟩) #v[]
    (.terminate (.call ⟨.fn "quantize", RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 65), (5, 55), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 207, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b205 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1232) (cdqeEffect (π.pc code 1232) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1232) (fun s => s.RIP = (π.pc code 1232)) (cdqeEffect (π.pc code 1232) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 1233) (leaR64Effect (π.pc code 1233) 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 0] []) (.reg (.gpr 2))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 1233) (fun s => s.RIP = (π.pc code 1233)) (leaR64Effect (π.pc code 1233) 2 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 1234) (mulssXmmM32Effect (π.pc code 1234) 4 1 (.base 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 2] []) (.reg (.mxcsr))) #v[24, 39, 57]
    (.letOp (n := 60) (.out (π.pc code 1234) (mulssXmmM32Effect (π.pc code 1234) 4 1 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 2] []) (.reg (.xmm 1))) #v[24, 39, 57]
    (.letOp (n := 61) (.exec (π.pc code 1234) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1234) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 1234) + BitVec.ofNat 64 4)) 4))) (mulssXmmM32Effect (π.pc code 1234) 4 1 (.base 2 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 2] [])) #v[24, 39, 57]
    (.letOp (n := 62) (.out (π.pc code 1235) (mulssXmmM32Effect (π.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[60, 59, 3, 55]
    (.letOp (n := 63) (.out (π.pc code 1235) (mulssXmmM32Effect (π.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 1))) #v[60, 59, 3, 55]
    (.letOp (n := 64) (.exec (π.pc code 1235) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1235) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 1235) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 1235) 5 1 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 3, .gpr 0] [])) #v[60, 59, 3, 55]
    (.letOp (n := 65) (.exec (π.pc code 1236) (ForAllInputs (DataStorePre (π.pc code 1236) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 1236) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 1236) 4 1 (.base 2 .none)) (Reg.operands [.xmm 1, .gpr 2] [])) #v[63, 57]
    (.terminate (.br ⟨.local 206, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b204 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1229) (movR32R32Effect (π.pc code 1229) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 1229) (fun s => s.RIP = (π.pc code 1229)) (movR32R32Effect (π.pc code 1229) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 1230) (andR32Imm8Effect (π.pc code 1230) 3 2 0xfe) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1230) (fun s => s.RIP = (π.pc code 1230)) (andR32Imm8Effect (π.pc code 1230) 3 2 0xfe) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 1231) (addR32R32Effect (π.pc code 1231) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 1231) (fun s => s.RIP = (π.pc code 1231)) (addR32R32Effect (π.pc code 1231) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 57]
    (.terminate (.br ⟨.local 205, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b203 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1218) (movqXmmM64Effect (π.pc code 1218) 6 0 (.sib 14 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 2] []) (.reg (.xmm 0))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 1218) (ForAllInputs (DataLoadPre (π.pc code 1218) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((π.pc code 1218) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 1218) 6 0 (.sib 14 (some 2) 2 .none)) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.letOp (n := 57) (.out (π.pc code 1219) (movapsXmmXmmEffect (π.pc code 1219) 3 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 1219) (fun s => s.RIP = (π.pc code 1219)) (movapsXmmXmmEffect (π.pc code 1219) 3 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 59) (.out (π.pc code 1220) (shufpsXmmXmmImm8Effect (π.pc code 1220) 4 2 2 0xe0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 1220) (fun s => s.RIP = (π.pc code 1220)) (shufpsXmmXmmImm8Effect (π.pc code 1220) 4 2 2 0xe0) (Reg.operands [.xmm 2, .xmm 2] [])) #v[57, 57]
    (.letOp (n := 61) (.out (π.pc code 1221) (movqXmmXmmEffect (π.pc code 1221) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2] []) (.reg (.xmm 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 1221) (fun s => s.RIP = (π.pc code 1221)) (movqXmmXmmEffect (π.pc code 1221) 4 2 2) (Reg.operands [.xmm 2] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 1222) (mulpsXmmXmmEffect (π.pc code 1222) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 61, 39]
    (.letOp (n := 64) (.out (π.pc code 1222) (mulpsXmmXmmEffect (π.pc code 1222) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 61, 39]
    (.letOp (n := 65) (.exec (π.pc code 1222) (FpMasked (fun s => s.RIP = (π.pc code 1222))) (mulpsXmmXmmEffect (π.pc code 1222) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 61, 39]
    (.letOp (n := 66) (.out (π.pc code 1223) (movqXmmM64Effect (π.pc code 1223) 5 2 (.sib 3 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.gpr 3, .gpr 2] []) (.reg (.xmm 2))) #v[3, 2]
    (.letOp (n := 67) (.exec (π.pc code 1223) (ForAllInputs (DataLoadPre (π.pc code 1223) (fun s => AddrMode.addr (.sib 3 (some 2) 2 .none) s ((π.pc code 1223) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 1223) 5 2 (.sib 3 (some 2) 2 .none)) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 2]
    (.letOp (n := 68) (.out (π.pc code 1224) (movqXmmXmmEffect (π.pc code 1224) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[64]
    (.letOp (n := 69) (.exec (π.pc code 1224) (fun s => s.RIP = (π.pc code 1224)) (movqXmmXmmEffect (π.pc code 1224) 4 0 0) (Reg.operands [.xmm 0] [])) #v[64]
    (.letOp (n := 70) (.out (π.pc code 1225) (mulpsXmmXmmEffect (π.pc code 1225) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[68, 66, 63]
    (.letOp (n := 71) (.out (π.pc code 1225) (mulpsXmmXmmEffect (π.pc code 1225) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[68, 66, 63]
    (.letOp (n := 72) (.exec (π.pc code 1225) (FpMasked (fun s => s.RIP = (π.pc code 1225))) (mulpsXmmXmmEffect (π.pc code 1225) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[68, 66, 63]
    (.letOp (n := 73) (.exec (π.pc code 1226) (ForAllInputs (DataStorePre (π.pc code 1226) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((π.pc code 1226) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 1226) 5 0 (.sib 14 (some 2) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 2] [])) #v[71, 14, 2]
    (.letOp (n := 74) (.out (π.pc code 1227) (testR8Imm8Effect (π.pc code 1227) 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 75) (.exec (π.pc code 1227) (fun s => s.RIP = (π.pc code 1227)) (testR8Imm8Effect (π.pc code 1227) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 76) (.pure (condOp 4)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 206, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 204, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 74), (22, 22), (23, 71), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b202 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1214) (subR32R32Effect (π.pc code 1214) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 0]
    (.letOp (n := 56) (.exec (π.pc code 1214) (fun s => s.RIP = (π.pc code 1214)) (subR32R32Effect (π.pc code 1214) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.letOp (n := 57) (.out (π.pc code 1215) (movR32R32Effect (π.pc code 1215) 2 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1215) (fun s => s.RIP = (π.pc code 1215)) (movR32R32Effect (π.pc code 1215) 2 5 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 1216) (cmpR32Imm8Effect (π.pc code 1216) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 1216) (fun s => s.RIP = (π.pc code 1216)) (cmpR32Imm8Effect (π.pc code 1216) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 205, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 203, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b201 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1208) (movR32M32LowEffect (π.pc code 1208) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1208) (ForAllInputs (DataLoadPre (π.pc code 1208) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1208) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1208) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1209) (movR32R32Effect (π.pc code 1209) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1209) (fun s => s.RIP = (π.pc code 1209)) (movR32R32Effect (π.pc code 1209) 2 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 1210) (andR32Imm8Effect (π.pc code 1210) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 1210) (fun s => s.RIP = (π.pc code 1210)) (andR32Imm8Effect (π.pc code 1210) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 1211) (movR32R32Effect (π.pc code 1211) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 1211) (fun s => s.RIP = (π.pc code 1211)) (movR32R32Effect (π.pc code 1211) 2 2 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 1212) (cmpR32R32Effect (π.pc code 1212) 2 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[55, 59]
    (.letOp (n := 64) (.exec (π.pc code 1212) (fun s => s.RIP = (π.pc code 1212)) (cmpR32R32Effect (π.pc code 1212) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[55, 59]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 206, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 202, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b200 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1200) (movupsXmmM128Effect (π.pc code 1200) 5 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1200) (ForAllInputs (DataLoadPre (π.pc code 1200) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1200) + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect (π.pc code 1200) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 1201) (movupsXmmM128Effect (π.pc code 1201) 4 4 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 3, .gpr 0] []) (.reg (.xmm 4))) #v[3, 0]
    (.letOp (n := 58) (.exec (π.pc code 1201) (ForAllInputs (DataLoadPre (π.pc code 1201) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1201) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 1201) 4 4 (.sib 3 (some 0) 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 59) (.out (π.pc code 1202) (mulpsXmmXmmEffect (π.pc code 1202) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 60) (.out (π.pc code 1202) (mulpsXmmXmmEffect (π.pc code 1202) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 25, 39]
    (.letOp (n := 61) (.exec (π.pc code 1202) (FpMasked (fun s => s.RIP = (π.pc code 1202))) (mulpsXmmXmmEffect (π.pc code 1202) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 62) (.out (π.pc code 1203) (mulpsXmmXmmEffect (π.pc code 1203) 3 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 1203) (mulpsXmmXmmEffect (π.pc code 1203) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 1203) (FpMasked (fun s => s.RIP = (π.pc code 1203))) (mulpsXmmXmmEffect (π.pc code 1203) 3 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[60, 57, 59]
    (.letOp (n := 65) (.exec (π.pc code 1204) (ForAllInputs (DataStorePre (π.pc code 1204) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1204) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 1204) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[63, 14, 0]
    (.letOp (n := 66) (.out (π.pc code 1205) (addR64Imm8Effect (π.pc code 1205) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 1205) (fun s => s.RIP = (π.pc code 1205)) (addR64Imm8Effect (π.pc code 1205) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.out (π.pc code 1206) (cmpR64R64Effect (π.pc code 1206) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 66]
    (.letOp (n := 69) (.exec (π.pc code 1206) (fun s => s.RIP = (π.pc code 1206)) (cmpR64R64Effect (π.pc code 1206) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 66]
    (.letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 200, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 201, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b199 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1194) (movR32M32LowEffect (π.pc code 1194) 2 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1194) (ForAllInputs (DataLoadPre (π.pc code 1194) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1194) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1194) 2 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1195) (movapsXmmXmmEffect (π.pc code 1195) 3 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 1195) (fun s => s.RIP = (π.pc code 1195)) (movapsXmmXmmEffect (π.pc code 1195) 3 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 59) (.out (π.pc code 1196) (xorR32R32Effect (π.pc code 1196) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1196) (fun s => s.RIP = (π.pc code 1196)) (xorR32R32Effect (π.pc code 1196) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 1197) (shufpsXmmXmmImm8Effect (π.pc code 1197) 4 2 2 0x0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 1197) (fun s => s.RIP = (π.pc code 1197)) (shufpsXmmXmmImm8Effect (π.pc code 1197) 4 2 2 0x0) (Reg.operands [.xmm 2, .xmm 2] [])) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 1198) (shrR32Effect (π.pc code 1198) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 1198) (fun s => s.RIP = (π.pc code 1198)) (shrR32Effect (π.pc code 1198) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 1199) (shlR64Effect (π.pc code 1199) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 1199) (fun s => s.RIP = (π.pc code 1199)) (shlR64Effect (π.pc code 1199) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.terminate (.br ⟨.local 200, RegMap.args [(0, 59), (1, 1), (2, 65), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 61), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b198 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1192) (cmpR32Imm8Effect (π.pc code 1192) 4 9 0x2) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 1192) (cmpR32Imm8Effect (π.pc code 1192) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 1192) (fun s => s.RIP = (π.pc code 1192)) (cmpR32Imm8Effect (π.pc code 1192) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 229, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 199, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b197 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1187) (leaR64Effect (π.pc code 1187) 2 (.base 3 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 1187) (fun s => s.RIP = (π.pc code 1187)) (leaR64Effect (π.pc code 1187) 2 (.base 3 (.d8 0x4))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 1188) (movR64R64Effect (π.pc code 1188) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 1188) (fun s => s.RIP = (π.pc code 1188)) (movR64R64Effect (π.pc code 1188) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 1189) (subR64R64Effect (π.pc code 1189) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 1189) (fun s => s.RIP = (π.pc code 1189)) (subR64R64Effect (π.pc code 1189) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 1190) (cmpR64Imm8Effect (π.pc code 1190) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 1190) (cmpR64Imm8Effect (π.pc code 1190) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 1190) (fun s => s.RIP = (π.pc code 1190)) (cmpR64Imm8Effect (π.pc code 1190) 0 0x8) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 222, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 198, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b196 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1184) (sqrtssXmmXmmEffect (π.pc code 1184) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 1184) (sqrtssXmmXmmEffect (π.pc code 1184) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 1184) (FpMasked (fun s => s.RIP = (π.pc code 1184))) (sqrtssXmmXmmEffect (π.pc code 1184) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 1185) (movssXmmM32Effect (π.pc code 1185) 8 1 (.rip (π.rel32 code 38))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 1185) (ForAllInputs (DataLoadPre (π.pc code 1185) (fun s => AddrMode.addr (.rip (π.rel32 code 38)) s ((π.pc code 1185) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1185) 8 1 (.rip (π.rel32 code 38))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 1186) (divssXmmXmmEffect (π.pc code 1186) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 56, 55]
    (.letOp (n := 61) (.out (π.pc code 1186) (divssXmmXmmEffect (π.pc code 1186) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[58, 56, 55]
    (.letOp (n := 62) (.exec (π.pc code 1186) (FpMasked (fun s => s.RIP = (π.pc code 1186))) (divssXmmXmmEffect (π.pc code 1186) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[58, 56, 55]
    (.terminate (.br ⟨.local 197, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b195 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1175) (movssXmmM32Effect (π.pc code 1175) 7 1 (.sib 14 (some 2) 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 2] []) (.reg (.xmm 1))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 1175) (ForAllInputs (DataLoadPre (π.pc code 1175) (fun s => AddrMode.addr (.sib 14 (some 2) 0 (.d8 0x8)) s ((π.pc code 1175) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 1175) 7 1 (.sib 14 (some 2) 0 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.letOp (n := 57) (.out (π.pc code 1176) (mulssXmmXmmEffect (π.pc code 1176) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 1176) (mulssXmmXmmEffect (π.pc code 1176) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[55, 55, 39]
    (.letOp (n := 59) (.exec (π.pc code 1176) (FpMasked (fun s => s.RIP = (π.pc code 1176))) (mulssXmmXmmEffect (π.pc code 1176) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 1177) (addssXmmXmmEffect (π.pc code 1177) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 23, 57]
    (.letOp (n := 61) (.out (π.pc code 1177) (addssXmmXmmEffect (π.pc code 1177) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[58, 23, 57]
    (.letOp (n := 62) (.exec (π.pc code 1177) (FpMasked (fun s => s.RIP = (π.pc code 1177))) (addssXmmXmmEffect (π.pc code 1177) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[58, 23, 57]
    (.letOp (n := 63) (.out (π.pc code 1178) (divssXmmXmmEffect (π.pc code 1178) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[61, 26, 60]
    (.letOp (n := 64) (.out (π.pc code 1178) (divssXmmXmmEffect (π.pc code 1178) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[61, 26, 60]
    (.letOp (n := 65) (.exec (π.pc code 1178) (FpMasked (fun s => s.RIP = (π.pc code 1178))) (divssXmmXmmEffect (π.pc code 1178) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[61, 26, 60]
    (.letOp (n := 66) (.out (π.pc code 1179) (addssXmmM32Effect (π.pc code 1179) 8 1 (.rip (π.rel32 code 37))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[64, 63]
    (.letOp (n := 67) (.out (π.pc code 1179) (addssXmmM32Effect (π.pc code 1179) 8 1 (.rip (π.rel32 code 37))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[64, 63]
    (.letOp (n := 68) (.exec (π.pc code 1179) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1179) (fun s => AddrMode.addr (.rip (π.rel32 code 37)) s ((π.pc code 1179) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 1179) 8 1 (.rip (π.rel32 code 37))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[64, 63]
    (.letOp (n := 69) (.out (π.pc code 1180) (movapsXmmXmmEffect (π.pc code 1180) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 1180) (fun s => s.RIP = (π.pc code 1180)) (movapsXmmXmmEffect (π.pc code 1180) 3 0 1) (Reg.operands [.xmm 1] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 1181) (pxorXmmXmmEffect (π.pc code 1181) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[67, 67]
    (.letOp (n := 72) (.exec (π.pc code 1181) (fun s => s.RIP = (π.pc code 1181)) (pxorXmmXmmEffect (π.pc code 1181) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[67, 67]
    (.letOp (n := 73) (.out (π.pc code 1182) (ucomissXmmXmmEffect (π.pc code 1182) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[71, 69, 66]
    (.letOp (n := 74) (.out (π.pc code 1182) (ucomissXmmXmmEffect (π.pc code 1182) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[71, 69, 66]
    (.letOp (n := 75) (.out (π.pc code 1182) (ucomissXmmXmmEffect (π.pc code 1182) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[71, 69, 66]
    (.letOp (n := 76) (.exec (π.pc code 1182) (FpMasked (fun s => s.RIP = (π.pc code 1182))) (ucomissXmmXmmEffect (π.pc code 1182) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[71, 69, 66]
    (.letOp (n := 77) (.pure (condOp 7)) #v[74, 75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 217, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 74), (19, 75), (22, 22), (23, 69), (24, 71), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 196, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 74), (19, 75), (22, 22), (23, 69), (24, 71), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b194 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1169) (movssXmmM32Effect (π.pc code 1169) 7 1 (.sib 14 (some 2) 0 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 2] []) (.reg (.xmm 1))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 1169) (ForAllInputs (DataLoadPre (π.pc code 1169) (fun s => AddrMode.addr (.sib 14 (some 2) 0 (.d8 0x4)) s ((π.pc code 1169) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 1169) 7 1 (.sib 14 (some 2) 0 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.letOp (n := 57) (.out (π.pc code 1170) (addR32Imm8Effect (π.pc code 1170) 3 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 1170) (fun s => s.RIP = (π.pc code 1170)) (addR32Imm8Effect (π.pc code 1170) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 1171) (mulssXmmXmmEffect (π.pc code 1171) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 1171) (mulssXmmXmmEffect (π.pc code 1171) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[55, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 1171) (FpMasked (fun s => s.RIP = (π.pc code 1171))) (mulssXmmXmmEffect (π.pc code 1171) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 1172) (addssXmmXmmEffect (π.pc code 1172) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 60, 59]
    (.letOp (n := 63) (.out (π.pc code 1172) (addssXmmXmmEffect (π.pc code 1172) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 60, 59]
    (.letOp (n := 64) (.exec (π.pc code 1172) (FpMasked (fun s => s.RIP = (π.pc code 1172))) (addssXmmXmmEffect (π.pc code 1172) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 60, 59]
    (.letOp (n := 65) (.out (π.pc code 1173) (cmpR32R32Effect (π.pc code 1173) 2 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[7, 57]
    (.letOp (n := 66) (.out (π.pc code 1173) (cmpR32R32Effect (π.pc code 1173) 2 7 0) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 0] []) (.flag .SF)) #v[7, 57]
    (.letOp (n := 67) (.out (π.pc code 1173) (cmpR32R32Effect (π.pc code 1173) 2 7 0) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 0] []) (.flag .OF)) #v[7, 57]
    (.letOp (n := 68) (.exec (π.pc code 1173) (fun s => s.RIP = (π.pc code 1173)) (cmpR32R32Effect (π.pc code 1173) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 57]
    (.letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 216, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 63), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 195, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 63), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b193 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1160) (movsxdR64R32Effect (π.pc code 1160) 3 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1160) (fun s => s.RIP = (π.pc code 1160)) (movsxdR64R32Effect (π.pc code 1160) 3 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 1161) (movR32M32LowEffect (π.pc code 1161) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1161) (ForAllInputs (DataLoadPre (π.pc code 1161) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1161) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1161) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1162) (movssXmmM32Effect (π.pc code 1162) 6 1 (.sib 14 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 1] []) (.reg (.xmm 1))) #v[14, 55]
    (.letOp (n := 60) (.exec (π.pc code 1162) (ForAllInputs (DataLoadPre (π.pc code 1162) (fun s => AddrMode.addr (.sib 14 (some 1) 2 .none) s ((π.pc code 1162) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1162) 6 1 (.sib 14 (some 1) 2 .none)) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 55]
    (.letOp (n := 61) (.out (π.pc code 1163) (leaR64Effect (π.pc code 1163) 2 (.abs (some 1) 2 0x0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1163) (fun s => s.RIP = (π.pc code 1163)) (leaR64Effect (π.pc code 1163) 2 (.abs (some 1) 2 0x0)) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 1164) (leaR32Effect (π.pc code 1164) 3 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 1164) (fun s => s.RIP = (π.pc code 1164)) (leaR32Effect (π.pc code 1164) 3 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.out (π.pc code 1165) (mulssXmmXmmEffect (π.pc code 1165) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[59, 59, 39]
    (.letOp (n := 66) (.out (π.pc code 1165) (mulssXmmXmmEffect (π.pc code 1165) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[59, 59, 39]
    (.letOp (n := 67) (.exec (π.pc code 1165) (FpMasked (fun s => s.RIP = (π.pc code 1165))) (mulssXmmXmmEffect (π.pc code 1165) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[59, 59, 39]
    (.letOp (n := 68) (.out (π.pc code 1166) (addssXmmXmmEffect (π.pc code 1166) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 66, 65]
    (.letOp (n := 69) (.out (π.pc code 1166) (addssXmmXmmEffect (π.pc code 1166) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 66, 65]
    (.letOp (n := 70) (.exec (π.pc code 1166) (FpMasked (fun s => s.RIP = (π.pc code 1166))) (addssXmmXmmEffect (π.pc code 1166) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 66, 65]
    (.letOp (n := 71) (.out (π.pc code 1167) (cmpR32R32Effect (π.pc code 1167) 2 7 1) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 1] []) (.flag .ZF)) #v[57, 63]
    (.letOp (n := 72) (.out (π.pc code 1167) (cmpR32R32Effect (π.pc code 1167) 2 7 1) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 1] []) (.flag .SF)) #v[57, 63]
    (.letOp (n := 73) (.out (π.pc code 1167) (cmpR32R32Effect (π.pc code 1167) 2 7 1) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 1] []) (.flag .OF)) #v[57, 63]
    (.letOp (n := 74) (.exec (π.pc code 1167) (fun s => s.RIP = (π.pc code 1167)) (cmpR32R32Effect (π.pc code 1167) 2 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[57, 63]
    (.letOp (n := 75) (.pure (condOp 14)) #v[71, 72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 219, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 69), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 194, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 69), (24, 66), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b192 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1155) (movR32M32LowEffect (π.pc code 1155) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1155) (ForAllInputs (DataLoadPre (π.pc code 1155) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1155) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1155) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1156) (movR32R32Effect (π.pc code 1156) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1156) (fun s => s.RIP = (π.pc code 1156)) (movR32R32Effect (π.pc code 1156) 2 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 1157) (andR32Imm8Effect (π.pc code 1157) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 1157) (fun s => s.RIP = (π.pc code 1157)) (andR32Imm8Effect (π.pc code 1157) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 1158) (andR32Imm8Effect (π.pc code 1158) 3 7 0x3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 62) (.out (π.pc code 1158) (andR32Imm8Effect (π.pc code 1158) 3 7 0x3) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 1158) (fun s => s.RIP = (π.pc code 1158)) (andR32Imm8Effect (π.pc code 1158) 3 7 0x3) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 216, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 193, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b191 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1141) (movupsXmmM128Effect (π.pc code 1141) 3 2 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.gpr 2] []) (.reg (.xmm 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 1141) (ForAllInputs (DataLoadPre (π.pc code 1141) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 1141) + BitVec.ofNat 64 3)) 16)) (movupsXmmM128Effect (π.pc code 1141) 3 2 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 1142) (addR64Imm8Effect (π.pc code 1142) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1142) (fun s => s.RIP = (π.pc code 1142)) (addR64Imm8Effect (π.pc code 1142) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 1143) (mulpsXmmXmmEffect (π.pc code 1143) 3 2 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 1143) (mulpsXmmXmmEffect (π.pc code 1143) 3 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2, .mxcsr] []) (.reg (.xmm 2))) #v[55, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 1143) (FpMasked (fun s => s.RIP = (π.pc code 1143))) (mulpsXmmXmmEffect (π.pc code 1143) 3 2 2) (Reg.operands [.xmm 2, .xmm 2, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 1144) (addssXmmXmmEffect (π.pc code 1144) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 60, 59]
    (.letOp (n := 63) (.out (π.pc code 1144) (addssXmmXmmEffect (π.pc code 1144) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 60, 59]
    (.letOp (n := 64) (.exec (π.pc code 1144) (FpMasked (fun s => s.RIP = (π.pc code 1144))) (addssXmmXmmEffect (π.pc code 1144) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 60, 59]
    (.letOp (n := 65) (.out (π.pc code 1145) (movapsXmmXmmEffect (π.pc code 1145) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[60]
    (.letOp (n := 66) (.exec (π.pc code 1145) (fun s => s.RIP = (π.pc code 1145)) (movapsXmmXmmEffect (π.pc code 1145) 3 1 2) (Reg.operands [.xmm 2] [])) #v[60]
    (.letOp (n := 67) (.out (π.pc code 1146) (shufpsXmmXmmImm8Effect (π.pc code 1146) 4 1 2 0x55) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2] []) (.reg (.xmm 1))) #v[65, 60]
    (.letOp (n := 68) (.exec (π.pc code 1146) (fun s => s.RIP = (π.pc code 1146)) (shufpsXmmXmmImm8Effect (π.pc code 1146) 4 1 2 0x55) (Reg.operands [.xmm 1, .xmm 2] [])) #v[65, 60]
    (.letOp (n := 69) (.out (π.pc code 1147) (addssXmmXmmEffect (π.pc code 1147) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[67, 63, 62]
    (.letOp (n := 70) (.out (π.pc code 1147) (addssXmmXmmEffect (π.pc code 1147) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[67, 63, 62]
    (.letOp (n := 71) (.exec (π.pc code 1147) (FpMasked (fun s => s.RIP = (π.pc code 1147))) (addssXmmXmmEffect (π.pc code 1147) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[67, 63, 62]
    (.letOp (n := 72) (.out (π.pc code 1148) (movapsXmmXmmEffect (π.pc code 1148) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[60]
    (.letOp (n := 73) (.exec (π.pc code 1148) (fun s => s.RIP = (π.pc code 1148)) (movapsXmmXmmEffect (π.pc code 1148) 3 0 2) (Reg.operands [.xmm 2] [])) #v[60]
    (.letOp (n := 74) (.out (π.pc code 1149) (unpckhpsXmmXmmEffect (π.pc code 1149) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2] []) (.reg (.xmm 0))) #v[72, 60]
    (.letOp (n := 75) (.exec (π.pc code 1149) (fun s => s.RIP = (π.pc code 1149)) (unpckhpsXmmXmmEffect (π.pc code 1149) 3 0 2) (Reg.operands [.xmm 0, .xmm 2] [])) #v[72, 60]
    (.letOp (n := 76) (.out (π.pc code 1150) (shufpsXmmXmmImm8Effect (π.pc code 1150) 4 2 2 0xff) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[60, 60]
    (.letOp (n := 77) (.exec (π.pc code 1150) (fun s => s.RIP = (π.pc code 1150)) (shufpsXmmXmmImm8Effect (π.pc code 1150) 4 2 2 0xff) (Reg.operands [.xmm 2, .xmm 2] [])) #v[60, 60]
    (.letOp (n := 78) (.out (π.pc code 1151) (addssXmmXmmEffect (π.pc code 1151) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[74, 70, 69]
    (.letOp (n := 79) (.out (π.pc code 1151) (addssXmmXmmEffect (π.pc code 1151) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[74, 70, 69]
    (.letOp (n := 80) (.exec (π.pc code 1151) (FpMasked (fun s => s.RIP = (π.pc code 1151))) (addssXmmXmmEffect (π.pc code 1151) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[74, 70, 69]
    (.letOp (n := 81) (.out (π.pc code 1152) (addssXmmXmmEffect (π.pc code 1152) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[79, 76, 78]
    (.letOp (n := 82) (.out (π.pc code 1152) (addssXmmXmmEffect (π.pc code 1152) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[79, 76, 78]
    (.letOp (n := 83) (.exec (π.pc code 1152) (FpMasked (fun s => s.RIP = (π.pc code 1152))) (addssXmmXmmEffect (π.pc code 1152) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[79, 76, 78]
    (.letOp (n := 84) (.out (π.pc code 1153) (cmpR64R64Effect (π.pc code 1153) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 57]
    (.letOp (n := 85) (.exec (π.pc code 1153) (fun s => s.RIP = (π.pc code 1153)) (cmpR64R64Effect (π.pc code 1153) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 57]
    (.letOp (n := 86) (.pure (condOp 5)) #v[84]
    (.terminate (.condBr (Fin.last 86) ⟨.local 191, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 82), (24, 70), (25, 76), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩ ⟨.local 192, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 82), (24, 70), (25, 76), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩)))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b190 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1136) (shrR32Effect (π.pc code 1136) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 1136) (fun s => s.RIP = (π.pc code 1136)) (shrR32Effect (π.pc code 1136) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 1137) (movR64R64Effect (π.pc code 1137) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 1137) (fun s => s.RIP = (π.pc code 1137)) (movR64R64Effect (π.pc code 1137) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 1138) (pxorXmmXmmEffect (π.pc code 1138) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 1138) (fun s => s.RIP = (π.pc code 1138)) (pxorXmmXmmEffect (π.pc code 1138) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 61) (.out (π.pc code 1139) (shlR64Effect (π.pc code 1139) 4 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 1139) (fun s => s.RIP = (π.pc code 1139)) (shlR64Effect (π.pc code 1139) 4 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 1140) (addR64R64Effect (π.pc code 1140) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 14] []) (.reg (.gpr 0))) #v[61, 14]
    (.letOp (n := 64) (.exec (π.pc code 1140) (fun s => s.RIP = (π.pc code 1140)) (addR64R64Effect (π.pc code 1140) 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[61, 14]
    (.terminate (.br ⟨.local 191, RegMap.args [(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b189 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1132) (movR32M32LowEffect (π.pc code 1132) 0 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1132) (ForAllInputs (DataLoadPre (π.pc code 1132) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 1132) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 1132) 0 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1133) (movR32R32Effect (π.pc code 1133) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1133) (fun s => s.RIP = (π.pc code 1133)) (movR32R32Effect (π.pc code 1133) 2 5 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 1134) (cmpR32Imm8Effect (π.pc code 1134) 4 9 0x2) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 60) (.out (π.pc code 1134) (cmpR32Imm8Effect (π.pc code 1134) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 61) (.exec (π.pc code 1134) (fun s => s.RIP = (π.pc code 1134)) (cmpR32Imm8Effect (π.pc code 1134) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 228, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 190, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b188 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1131) (movR64M64Effect (π.pc code 1131) 3 (.base 7 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 1131) (ForAllInputs (DataLoadPre (π.pc code 1131) (fun s => AddrMode.addr (.base 7 (.d8 0x78)) s ((π.pc code 1131) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 1131) 3 (.base 7 (.d8 0x78))) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 189, RegMap.args [(1, 1), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b187 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1128) (movR64M64Effect (π.pc code 1128) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1128) (ForAllInputs (DataLoadPre (π.pc code 1128) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1128) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1128) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1129) (movR64M64Effect (π.pc code 1129) 3 (.base 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1129) (ForAllInputs (DataLoadPre (π.pc code 1129) (fun s => AddrMode.addr (.base 0 (.d32 0x90)) s ((π.pc code 1129) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1129) 3 (.base 0 (.d32 0x90))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 130, RegMap.args [(0, 55), (1, 1), (3, 57), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b186 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 26, RegMap.args (entryMap (live 186)) 55⟩)

@[cfg_block] noncomputable def b185 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1120) (movssXmmM32Effect (π.pc code 1120) 6 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1120) (ForAllInputs (DataLoadPre (π.pc code 1120) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1120) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1120) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 1121) (mulssXmmXmmEffect (π.pc code 1121) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 1121) (mulssXmmXmmEffect (π.pc code 1121) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 25, 39]
    (.letOp (n := 59) (.exec (π.pc code 1121) (FpMasked (fun s => s.RIP = (π.pc code 1121))) (mulssXmmXmmEffect (π.pc code 1121) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 60) (.out (π.pc code 1122) (mulssXmmM32Effect (π.pc code 1122) 5 0 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 2, .gpr 0] []) (.reg (.mxcsr))) #v[58, 57, 2, 0]
    (.letOp (n := 61) (.out (π.pc code 1122) (mulssXmmM32Effect (π.pc code 1122) 5 0 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 2, .gpr 0] []) (.reg (.xmm 0))) #v[58, 57, 2, 0]
    (.letOp (n := 62) (.exec (π.pc code 1122) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1122) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 1122) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 1122) 5 0 (.sib 2 (some 0) 0 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 2, .gpr 0] [])) #v[58, 57, 2, 0]
    (.letOp (n := 63) (.exec (π.pc code 1123) (ForAllInputs (DataStorePre (π.pc code 1123) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1123) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 1123) 5 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 3, .gpr 0] [])) #v[61, 3, 0]
    (.letOp (n := 64) (.out (π.pc code 1124) (addR64Imm8Effect (π.pc code 1124) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 65) (.exec (π.pc code 1124) (fun s => s.RIP = (π.pc code 1124)) (addR64Imm8Effect (π.pc code 1124) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 66) (.out (π.pc code 1125) (cmpMREffect (π.pc code 1125) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[64, 4]
    (.letOp (n := 67) (.exec (π.pc code 1125) (ForAllInputs (DataLoadPre (π.pc code 1125) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s ((π.pc code 1125) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 1125) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 185, RegMap.args [(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 186, RegMap.args [(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b184 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1118) (leaR64Effect (π.pc code 1118) 2 (.sib 12 (some 10) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12, .gpr 10] []) (.reg (.gpr 2))) #v[12, 10]
    (.letOp (n := 56) (.exec (π.pc code 1118) (fun s => s.RIP = (π.pc code 1118)) (leaR64Effect (π.pc code 1118) 2 (.sib 12 (some 10) 0 .none)) (Reg.operands [.gpr 12, .gpr 10] [])) #v[12, 10]
    (.letOp (n := 57) (.out (π.pc code 1119) (xorR32R32Effect (π.pc code 1119) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1119) (fun s => s.RIP = (π.pc code 1119)) (xorR32R32Effect (π.pc code 1119) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 185, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b183 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1115) (pxorXmmXmmEffect (π.pc code 1115) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 1115) (fun s => s.RIP = (π.pc code 1115)) (pxorXmmXmmEffect (π.pc code 1115) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 1116) (xorR32R32Effect (π.pc code 1116) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1116) (fun s => s.RIP = (π.pc code 1116)) (xorR32R32Effect (π.pc code 1116) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 116, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b182 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1110) (movR64M64Effect (π.pc code 1110) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1110) (ForAllInputs (DataLoadPre (π.pc code 1110) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1110) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1110) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1111) (cmpMImm8Effect (π.pc code 1111) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 1111) (cmpMImm8Effect (π.pc code 1111) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 1111) (ForAllInputs (DataLoadPre (π.pc code 1111) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 1111) + BitVec.ofNat 64 8)) 4)) (cmpMImm8Effect (π.pc code 1111) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 1112) (movR64M64Effect (π.pc code 1112) 5 (.base 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 1112) (ForAllInputs (DataLoadPre (π.pc code 1112) (fun s => AddrMode.addr (.base 0 (.d8 0x38)) s ((π.pc code 1112) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 1112) 5 (.base 0 (.d8 0x38))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 1113) (movR64M64Effect (π.pc code 1113) 3 (.base 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 1113) (ForAllInputs (DataLoadPre (π.pc code 1113) (fun s => AddrMode.addr (.base 0 (.d32 0x90)) s ((π.pc code 1113) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1113) 3 (.base 0 (.d32 0x90))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 64) ⟨.local 113, RegMap.args [(0, 55), (1, 1), (3, 62), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 183, RegMap.args [(0, 55), (1, 1), (3, 62), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b181 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1104) (movssXmmM32Effect (π.pc code 1104) 6 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1104) (ForAllInputs (DataLoadPre (π.pc code 1104) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1104) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1104) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 1105) (addssXmmM32Effect (π.pc code 1105) 5 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 3, 0]
    (.letOp (n := 58) (.out (π.pc code 1105) (addssXmmM32Effect (π.pc code 1105) 5 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 3, 0]
    (.letOp (n := 59) (.exec (π.pc code 1105) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1105) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1105) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 1105) 5 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 3, .gpr 0] [])) #v[55, 39, 3, 0]
    (.letOp (n := 60) (.exec (π.pc code 1106) (ForAllInputs (DataStorePre (π.pc code 1106) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1106) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 1106) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[58, 14, 0]
    (.letOp (n := 61) (.out (π.pc code 1107) (addR64Imm8Effect (π.pc code 1107) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 1107) (fun s => s.RIP = (π.pc code 1107)) (addR64Imm8Effect (π.pc code 1107) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 1108) (cmpMREffect (π.pc code 1108) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[61, 4]
    (.letOp (n := 64) (.exec (π.pc code 1108) (ForAllInputs (DataLoadPre (π.pc code 1108) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s ((π.pc code 1108) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 1108) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 181, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 182, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b180 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1103) (xorR32R32Effect (π.pc code 1103) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1103) (fun s => s.RIP = (π.pc code 1103)) (xorR32R32Effect (π.pc code 1103) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 181, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b179 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1099) (movR64M64Effect (π.pc code 1099) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1099) (ForAllInputs (DataLoadPre (π.pc code 1099) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 1099) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1099) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1100) (movR64M64Effect (π.pc code 1100) 5 (.base 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1100) (ForAllInputs (DataLoadPre (π.pc code 1100) (fun s => AddrMode.addr (.base 0 (.d8 0x38)) s ((π.pc code 1100) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 1100) 5 (.base 0 (.d8 0x38))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 1101) (movR64M64Effect (π.pc code 1101) 3 (.base 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 1101) (ForAllInputs (DataLoadPre (π.pc code 1101) (fun s => AddrMode.addr (.base 0 (.d32 0x90)) s ((π.pc code 1101) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 1101) 3 (.base 0 (.d32 0x90))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 113, RegMap.args [(0, 55), (1, 1), (3, 59), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b178 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 151, RegMap.args (entryMap (live 178)) 55⟩)

@[cfg_block] noncomputable def b177 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1092) (movssXmmM32Effect (π.pc code 1092) 6 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1092) (ForAllInputs (DataLoadPre (π.pc code 1092) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1092) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1092) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 1093) (addssXmmM32Effect (π.pc code 1093) 5 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 3, 0]
    (.letOp (n := 58) (.out (π.pc code 1093) (addssXmmM32Effect (π.pc code 1093) 5 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 3, 0]
    (.letOp (n := 59) (.exec (π.pc code 1093) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1093) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1093) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 1093) 5 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 3, .gpr 0] [])) #v[55, 39, 3, 0]
    (.letOp (n := 60) (.exec (π.pc code 1094) (ForAllInputs (DataStorePre (π.pc code 1094) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1094) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 1094) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[58, 14, 0]
    (.letOp (n := 61) (.out (π.pc code 1095) (addR64Imm8Effect (π.pc code 1095) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 1095) (fun s => s.RIP = (π.pc code 1095)) (addR64Imm8Effect (π.pc code 1095) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 1096) (cmpMREffect (π.pc code 1096) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[61, 4]
    (.letOp (n := 64) (.exec (π.pc code 1096) (ForAllInputs (DataLoadPre (π.pc code 1096) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s ((π.pc code 1096) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 1096) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 177, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 178, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b176 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1091) (xorR32R32Effect (π.pc code 1091) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1091) (fun s => s.RIP = (π.pc code 1091)) (xorR32R32Effect (π.pc code 1091) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 177, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b175 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1087) (movssXmmM32Effect (π.pc code 1087) 8 2 (.rip (π.rel32 code 36))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1087) (ForAllInputs (DataLoadPre (π.pc code 1087) (fun s => AddrMode.addr (.rip (π.rel32 code 36)) s ((π.pc code 1087) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1087) 8 2 (.rip (π.rel32 code 36))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1088) (movR32M32Effect (π.pc code 1088) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1088) (ForAllInputs (DataLoadPre (π.pc code 1088) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1088) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1088) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1089) (divssXmmXmmEffect (π.pc code 1089) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 1089) (divssXmmXmmEffect (π.pc code 1089) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[55, 23, 39]
    (.letOp (n := 61) (.exec (π.pc code 1089) (FpMasked (fun s => s.RIP = (π.pc code 1089))) (divssXmmXmmEffect (π.pc code 1089) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.terminate (.br ⟨.local 120, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 60), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b174 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1085) (ForAllInputs (DataStorePre (π.pc code 1085) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1085) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 1085) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 56) (.out (π.pc code 1086) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1087)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 1086) (ForAllInputs (DataPushPre (π.pc code 1086))) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1087)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 1087⟩) #v[]
    (.terminate (.call ⟨.fn "sqrtf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 175, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b173 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1079) (movssXmmM32Effect (π.pc code 1079) 8 0 (.rip (π.rel32 code 34))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1079) (ForAllInputs (DataLoadPre (π.pc code 1079) (fun s => AddrMode.addr (.rip (π.rel32 code 34)) s ((π.pc code 1079) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1079) 8 0 (.rip (π.rel32 code 34))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1080) (divssXmmM32Effect (π.pc code 1080) 9 1 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[24, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 1080) (divssXmmM32Effect (π.pc code 1080) 9 1 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.xmm 1))) #v[24, 39, 4]
    (.letOp (n := 59) (.exec (π.pc code 1080) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1080) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s ((π.pc code 1080) + BitVec.ofNat 64 9)) 4))) (divssXmmM32Effect (π.pc code 1080) 9 1 (.sib 4 none 0 (.d32 0xc4))) (Reg.operands [.xmm 1, .mxcsr, .gpr 4] [])) #v[24, 39, 4]
    (.letOp (n := 60) (.out (π.pc code 1081) (addssXmmXmmEffect (π.pc code 1081) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 58, 57]
    (.letOp (n := 61) (.out (π.pc code 1081) (addssXmmXmmEffect (π.pc code 1081) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 58, 57]
    (.letOp (n := 62) (.exec (π.pc code 1081) (FpMasked (fun s => s.RIP = (π.pc code 1081))) (addssXmmXmmEffect (π.pc code 1081) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 58, 57]
    (.letOp (n := 63) (.out (π.pc code 1082) (pxorXmmXmmEffect (π.pc code 1082) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[58, 58]
    (.letOp (n := 64) (.exec (π.pc code 1082) (fun s => s.RIP = (π.pc code 1082)) (pxorXmmXmmEffect (π.pc code 1082) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[58, 58]
    (.letOp (n := 65) (.out (π.pc code 1083) (ucomissXmmXmmEffect (π.pc code 1083) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 61, 60]
    (.letOp (n := 66) (.out (π.pc code 1083) (ucomissXmmXmmEffect (π.pc code 1083) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[63, 61, 60]
    (.letOp (n := 67) (.out (π.pc code 1083) (ucomissXmmXmmEffect (π.pc code 1083) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[63, 61, 60]
    (.letOp (n := 68) (.exec (π.pc code 1083) (FpMasked (fun s => s.RIP = (π.pc code 1083))) (ucomissXmmXmmEffect (π.pc code 1083) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[63, 61, 60]
    (.letOp (n := 69) (.pure (condOp 6)) #v[66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 119, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 174, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b172 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1077) (movR32M32Effect (π.pc code 1077) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1077) (ForAllInputs (DataLoadPre (π.pc code 1077) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1077) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 1077) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 166, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b171 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1075) (ForAllInputs (DataStorePre (π.pc code 1075) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1075) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 1075) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 56) (.out (π.pc code 1076) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1077)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 1076) (ForAllInputs (DataPushPre (π.pc code 1076))) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1077)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 1077⟩) #v[]
    (.terminate (.call ⟨.fn "sqrtf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 172, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b170 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1069) (movssXmmM32Effect (π.pc code 1069) 8 0 (.rip (π.rel32 code 32))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1069) (ForAllInputs (DataLoadPre (π.pc code 1069) (fun s => AddrMode.addr (.rip (π.rel32 code 32)) s ((π.pc code 1069) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1069) 8 0 (.rip (π.rel32 code 32))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1070) (divssXmmM32Effect (π.pc code 1070) 9 1 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[24, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 1070) (divssXmmM32Effect (π.pc code 1070) 9 1 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.xmm 1))) #v[24, 39, 4]
    (.letOp (n := 59) (.exec (π.pc code 1070) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1070) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s ((π.pc code 1070) + BitVec.ofNat 64 9)) 4))) (divssXmmM32Effect (π.pc code 1070) 9 1 (.sib 4 none 0 (.d32 0xc4))) (Reg.operands [.xmm 1, .mxcsr, .gpr 4] [])) #v[24, 39, 4]
    (.letOp (n := 60) (.out (π.pc code 1071) (addssXmmXmmEffect (π.pc code 1071) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 58, 57]
    (.letOp (n := 61) (.out (π.pc code 1071) (addssXmmXmmEffect (π.pc code 1071) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 58, 57]
    (.letOp (n := 62) (.exec (π.pc code 1071) (FpMasked (fun s => s.RIP = (π.pc code 1071))) (addssXmmXmmEffect (π.pc code 1071) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 58, 57]
    (.letOp (n := 63) (.out (π.pc code 1072) (pxorXmmXmmEffect (π.pc code 1072) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[58, 58]
    (.letOp (n := 64) (.exec (π.pc code 1072) (fun s => s.RIP = (π.pc code 1072)) (pxorXmmXmmEffect (π.pc code 1072) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[58, 58]
    (.letOp (n := 65) (.out (π.pc code 1073) (ucomissXmmXmmEffect (π.pc code 1073) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 61, 60]
    (.letOp (n := 66) (.out (π.pc code 1073) (ucomissXmmXmmEffect (π.pc code 1073) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[63, 61, 60]
    (.letOp (n := 67) (.out (π.pc code 1073) (ucomissXmmXmmEffect (π.pc code 1073) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[63, 61, 60]
    (.letOp (n := 68) (.exec (π.pc code 1073) (FpMasked (fun s => s.RIP = (π.pc code 1073))) (ucomissXmmXmmEffect (π.pc code 1073) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[63, 61, 60]
    (.letOp (n := 69) (.pure (condOp 6)) #v[66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 119, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 171, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b169 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 130, RegMap.args (entryMap (live 169)) 55⟩)

@[cfg_block] noncomputable def b168 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1061) (movssXmmM32Effect (π.pc code 1061) 6 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 1061) (ForAllInputs (DataLoadPre (π.pc code 1061) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 1061) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 1061) 6 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 1062) (mulssXmmXmmEffect (π.pc code 1062) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 1062) (mulssXmmXmmEffect (π.pc code 1062) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 25, 39]
    (.letOp (n := 59) (.exec (π.pc code 1062) (FpMasked (fun s => s.RIP = (π.pc code 1062))) (mulssXmmXmmEffect (π.pc code 1062) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 60) (.out (π.pc code 1063) (mulssXmmM32Effect (π.pc code 1063) 6 0 (.sib 5 (some 0) 0 (.d8 0x0))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 5, .gpr 0] []) (.reg (.mxcsr))) #v[58, 57, 5, 0]
    (.letOp (n := 61) (.out (π.pc code 1063) (mulssXmmM32Effect (π.pc code 1063) 6 0 (.sib 5 (some 0) 0 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 5, .gpr 0] []) (.reg (.xmm 0))) #v[58, 57, 5, 0]
    (.letOp (n := 62) (.exec (π.pc code 1063) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1063) (fun s => AddrMode.addr (.sib 5 (some 0) 0 (.d8 0x0)) s ((π.pc code 1063) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 1063) 6 0 (.sib 5 (some 0) 0 (.d8 0x0))) (Reg.operands [.xmm 0, .mxcsr, .gpr 5, .gpr 0] [])) #v[58, 57, 5, 0]
    (.letOp (n := 63) (.exec (π.pc code 1064) (ForAllInputs (DataStorePre (π.pc code 1064) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 1064) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 1064) 5 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 3, .gpr 0] [])) #v[61, 3, 0]
    (.letOp (n := 64) (.out (π.pc code 1065) (addR64Imm8Effect (π.pc code 1065) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 65) (.exec (π.pc code 1065) (fun s => s.RIP = (π.pc code 1065)) (addR64Imm8Effect (π.pc code 1065) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 66) (.out (π.pc code 1066) (cmpMREffect (π.pc code 1066) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[64, 4]
    (.letOp (n := 67) (.exec (π.pc code 1066) (ForAllInputs (DataLoadPre (π.pc code 1066) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s ((π.pc code 1066) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 1066) 8 64 0 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 168, RegMap.args [(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 169, RegMap.args [(0, 64), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b167 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1058) (movR64M64Effect (π.pc code 1058) 0 (.sib 4 none 0 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1058) (ForAllInputs (DataLoadPre (π.pc code 1058) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((π.pc code 1058) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1058) 0 (.sib 4 none 0 (.d32 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1059) (addR64R64Effect (π.pc code 1059) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 55]
    (.letOp (n := 58) (.exec (π.pc code 1059) (fun s => s.RIP = (π.pc code 1059)) (addR64R64Effect (π.pc code 1059) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 55]
    (.letOp (n := 59) (.out (π.pc code 1060) (xorR32R32Effect (π.pc code 1060) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 1060) (fun s => s.RIP = (π.pc code 1060)) (xorR32R32Effect (π.pc code 1060) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 168, RegMap.args [(0, 59), (1, 1), (3, 3), (4, 4), (5, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b166 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1054) (movssXmmM32Effect (π.pc code 1054) 8 2 (.rip (π.rel32 code 31))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1054) (ForAllInputs (DataLoadPre (π.pc code 1054) (fun s => AddrMode.addr (.rip (π.rel32 code 31)) s ((π.pc code 1054) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 1054) 8 2 (.rip (π.rel32 code 31))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1055) (divssXmmXmmEffect (π.pc code 1055) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 1055) (divssXmmXmmEffect (π.pc code 1055) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 1055) (FpMasked (fun s => s.RIP = (π.pc code 1055))) (divssXmmXmmEffect (π.pc code 1055) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 1056) (cmpR32Imm8Effect (π.pc code 1056) 4 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 1056) (fun s => s.RIP = (π.pc code 1056)) (cmpR32Imm8Effect (π.pc code 1056) 4 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 120, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 167, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b165 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1053) (sqrtssXmmXmmEffect (π.pc code 1053) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 1053) (sqrtssXmmXmmEffect (π.pc code 1053) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 1053) (FpMasked (fun s => s.RIP = (π.pc code 1053))) (sqrtssXmmXmmEffect (π.pc code 1053) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.terminate (.br ⟨.local 166, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b164 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1048) (divssXmmM32Effect (π.pc code 1048) 9 0 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[23, 39, 4]
    (.letOp (n := 56) (.out (π.pc code 1048) (divssXmmM32Effect (π.pc code 1048) 9 0 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[23, 39, 4]
    (.letOp (n := 57) (.exec (π.pc code 1048) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1048) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s ((π.pc code 1048) + BitVec.ofNat 64 9)) 4))) (divssXmmM32Effect (π.pc code 1048) 9 0 (.sib 4 none 0 (.d32 0xc4))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[23, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 1049) (pxorXmmXmmEffect (π.pc code 1049) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 59) (.exec (π.pc code 1049) (fun s => s.RIP = (π.pc code 1049)) (pxorXmmXmmEffect (π.pc code 1049) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 60) (.out (π.pc code 1050) (addssXmmM32Effect (π.pc code 1050) 8 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 55]
    (.letOp (n := 61) (.out (π.pc code 1050) (addssXmmM32Effect (π.pc code 1050) 8 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 55]
    (.letOp (n := 62) (.exec (π.pc code 1050) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 1050) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 1050) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 1050) 8 0 (.rip (π.rel32 code 30))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[56, 55]
    (.letOp (n := 63) (.out (π.pc code 1051) (ucomissXmmXmmEffect (π.pc code 1051) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 61, 60]
    (.letOp (n := 64) (.out (π.pc code 1051) (ucomissXmmXmmEffect (π.pc code 1051) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[58, 61, 60]
    (.letOp (n := 65) (.out (π.pc code 1051) (ucomissXmmXmmEffect (π.pc code 1051) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[58, 61, 60]
    (.letOp (n := 66) (.exec (π.pc code 1051) (FpMasked (fun s => s.RIP = (π.pc code 1051))) (ucomissXmmXmmEffect (π.pc code 1051) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[58, 61, 60]
    (.letOp (n := 67) (.pure (condOp 7)) #v[64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 171, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 165, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b163 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1045) (xorR32R32Effect (π.pc code 1045) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 1045) (fun s => s.RIP = (π.pc code 1045)) (xorR32R32Effect (π.pc code 1045) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1046) (xorR32R32Effect (π.pc code 1046) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1046) (fun s => s.RIP = (π.pc code 1046)) (xorR32R32Effect (π.pc code 1046) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 74, RegMap.args [(0, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b162 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1037) (movR64R64Effect (π.pc code 1037) 9 14) (EffectPart.reads (.reg (.gpr 9)) [.gpr 14] []) (.reg (.gpr 9))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 1037) (fun s => s.RIP = (π.pc code 1037)) (movR64R64Effect (π.pc code 1037) 9 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 1038) (movR64R64Effect (π.pc code 1038) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 1038) (fun s => s.RIP = (π.pc code 1038)) (movR64R64Effect (π.pc code 1038) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 1039) (movR64R64Effect (π.pc code 1039) 10 3) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3] []) (.reg (.gpr 10))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 1039) (fun s => s.RIP = (π.pc code 1039)) (movR64R64Effect (π.pc code 1039) 10 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 1040) (movR64M64Effect (π.pc code 1040) 5 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 1040) (ForAllInputs (DataLoadPre (π.pc code 1040) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 1040) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1040) 5 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 1041) (movR32R32Effect (π.pc code 1041) 3 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 12] []) (.reg (.gpr 3))) #v[12]
    (.letOp (n := 64) (.exec (π.pc code 1041) (fun s => s.RIP = (π.pc code 1041)) (movR32R32Effect (π.pc code 1041) 3 3 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 65) (.out (π.pc code 1042) (movR64M64Effect (π.pc code 1042) 14 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 1042) (ForAllInputs (DataLoadPre (π.pc code 1042) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 1042) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1042) 14 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 1043) (movR64M64Effect (π.pc code 1043) 12 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 1043) (ForAllInputs (DataLoadPre (π.pc code 1043) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1043) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1043) 12 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 49, RegMap.args [(3, 63), (4, 4), (5, 61), (6, 6), (7, 57), (8, 8), (9, 55), (10, 59), (11, 11), (12, 67), (13, 13), (14, 65), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b161 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1032) (testR32R32Effect (π.pc code 1032) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.out (π.pc code 1032) (testR32R32Effect (π.pc code 1032) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 1032) (testR32R32Effect (π.pc code 1032) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 1032) (fun s => s.RIP = (π.pc code 1032)) (testR32R32Effect (π.pc code 1032) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.out (π.pc code 1033) (movR64M64Effect (π.pc code 1033) 11 (.sib 4 none 0 (.d32 0x120))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 1033) (ForAllInputs (DataLoadPre (π.pc code 1033) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x120)) s ((π.pc code 1033) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 1033) 11 (.sib 4 none 0 (.d32 0x120))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 1034) (pxorXmmXmmEffect (π.pc code 1034) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 62) (.exec (π.pc code 1034) (fun s => s.RIP = (π.pc code 1034)) (pxorXmmXmmEffect (π.pc code 1034) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 63) (.out (π.pc code 1035) (movssXmmM32Effect (π.pc code 1035) 9 2 (.sib 4 none 0 (.d32 0x118))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 4] []) (.reg (.xmm 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 1035) (ForAllInputs (DataLoadPre (π.pc code 1035) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x118)) s ((π.pc code 1035) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 1035) 9 2 (.sib 4 none 0 (.d32 0x118))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 65) ⟨.local 159, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (24, 61), (25, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 162, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (24, 61), (25, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b160 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1025) (movR64M64Effect (π.pc code 1025) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1025) (ForAllInputs (DataLoadPre (π.pc code 1025) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 1025) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1025) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 1026) (movssXmmM32Effect (π.pc code 1026) 9 1 (.sib 4 none 0 (.d32 0x11c))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 1026) (ForAllInputs (DataLoadPre (π.pc code 1026) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x11c)) s ((π.pc code 1026) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 1026) 9 1 (.sib 4 none 0 (.d32 0x11c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 1027) (divssXmmXmmEffect (π.pc code 1027) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 1027) (divssXmmXmmEffect (π.pc code 1027) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[57, 23, 39]
    (.letOp (n := 61) (.exec (π.pc code 1027) (FpMasked (fun s => s.RIP = (π.pc code 1027))) (divssXmmXmmEffect (π.pc code 1027) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[57, 23, 39]
    (.letOp (n := 62) (.out (π.pc code 1028) (addR64R64Effect (π.pc code 1028) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 55]
    (.letOp (n := 63) (.exec (π.pc code 1028) (fun s => s.RIP = (π.pc code 1028)) (addR64R64Effect (π.pc code 1028) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 55]
    (.letOp (n := 64) (.exec (π.pc code 1029) (ForAllInputs (DataStorePre (π.pc code 1029) (fun s => AddrMode.addr (.base 3 (.d8 0xfc)) s ((π.pc code 1029) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 1029) 5 1 (.base 3 (.d8 0xfc))) (Reg.operands [.xmm 1, .gpr 3] [])) #v[60, 3]
    (.letOp (n := 65) (.out (π.pc code 1030) (cmpR64R64Effect (π.pc code 1030) 3 13) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 13] []) (.flag .ZF)) #v[3, 13]
    (.letOp (n := 66) (.exec (π.pc code 1030) (fun s => s.RIP = (π.pc code 1030)) (cmpR64R64Effect (π.pc code 1030) 3 13) (Reg.operands [.gpr 3, .gpr 13] [])) #v[3, 13]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 63, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 161, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b159 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1019) (movapsXmmXmmEffect (π.pc code 1019) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[25]
    (.letOp (n := 56) (.exec (π.pc code 1019) (fun s => s.RIP = (π.pc code 1019)) (movapsXmmXmmEffect (π.pc code 1019) 3 0 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 57) (.out (π.pc code 1020) (addR64Imm8Effect (π.pc code 1020) 3 0x4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 1020) (fun s => s.RIP = (π.pc code 1020)) (addR64Imm8Effect (π.pc code 1020) 3 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 1021) (ForAllInputs (DataStorePre (π.pc code 1021) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x11c)) s ((π.pc code 1021) + BitVec.ofNat 64 9)) 4)) (movssM32XmmEffect (π.pc code 1021) 9 1 (.sib 4 none 0 (.d32 0x11c))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 60) (.exec (π.pc code 1022) (ForAllInputs (DataStorePre (π.pc code 1022) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x120)) s ((π.pc code 1022) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 1022) 11 (.sib 4 none 0 (.d32 0x120))) (Reg.operands [.gpr 11, .gpr 4] [])) #v[11, 4]
    (.letOp (n := 61) (.exec (π.pc code 1023) (ForAllInputs (DataStorePre (π.pc code 1023) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x118)) s ((π.pc code 1023) + BitVec.ofNat 64 9)) 4)) (movssM32XmmEffect (π.pc code 1023) 9 2 (.sib 4 none 0 (.d32 0x118))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[25, 4]
    (.letOp (n := 62) (.out (π.pc code 1024) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1025)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 1024) (ForAllInputs (DataPushPre (π.pc code 1024))) (callEffect (fun _ => (π.sym "sqrtf")) (π.pc code 1025)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 1025⟩) #v[]
    (.terminate (.call ⟨.fn "sqrtf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 62), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 160, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b158 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 1012) (ForAllInputs (DataStorePre (π.pc code 1012) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1012) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1012) 12 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (.letOp (n := 56) (.out (π.pc code 1013) (movR32R32Effect (π.pc code 1013) 3 12 3) (EffectPart.reads (.reg (.gpr 12)) [.gpr 3] []) (.reg (.gpr 12))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 1013) (fun s => s.RIP = (π.pc code 1013)) (movR32R32Effect (π.pc code 1013) 3 12 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 1014) (movR64R64Effect (π.pc code 1014) 3 10) (EffectPart.reads (.reg (.gpr 3)) [.gpr 10] []) (.reg (.gpr 3))) #v[10]
    (.letOp (n := 59) (.exec (π.pc code 1014) (fun s => s.RIP = (π.pc code 1014)) (movR64R64Effect (π.pc code 1014) 3 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 1015) (ForAllInputs (DataStorePre (π.pc code 1015) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 1015) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1015) 5 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 61) (.out (π.pc code 1016) (movR64R64Effect (π.pc code 1016) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 1016) (fun s => s.RIP = (π.pc code 1016)) (movR64R64Effect (π.pc code 1016) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.exec (π.pc code 1017) (ForAllInputs (DataStorePre (π.pc code 1017) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 1017) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1017) 14 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.letOp (n := 64) (.out (π.pc code 1018) (movR64R64Effect (π.pc code 1018) 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 9] []) (.reg (.gpr 14))) #v[9]
    (.letOp (n := 65) (.exec (π.pc code 1018) (fun s => s.RIP = (π.pc code 1018)) (movR64R64Effect (π.pc code 1018) 14 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.terminate (.br ⟨.local 159, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 13), (14, 64), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b157 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1007) (pxorXmmXmmEffect (π.pc code 1007) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 1007) (fun s => s.RIP = (π.pc code 1007)) (pxorXmmXmmEffect (π.pc code 1007) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 1008) (movR64R64Effect (π.pc code 1008) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 1008) (fun s => s.RIP = (π.pc code 1008)) (movR64R64Effect (π.pc code 1008) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 1009) (pxorXmmXmmEffect (π.pc code 1009) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 1009) (fun s => s.RIP = (π.pc code 1009)) (pxorXmmXmmEffect (π.pc code 1009) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 1010) (ucomissXmmXmmEffect (π.pc code 1010) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 62) (.out (π.pc code 1010) (ucomissXmmXmmEffect (π.pc code 1010) 3 0 2) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 2, .mxcsr] []) (.flag .CF)) #v[55, 25, 39]
    (.letOp (n := 63) (.out (π.pc code 1010) (ucomissXmmXmmEffect (π.pc code 1010) 3 0 2) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 2, .mxcsr] []) (.flag .ZF)) #v[55, 25, 39]
    (.letOp (n := 64) (.exec (π.pc code 1010) (FpMasked (fun s => s.RIP = (π.pc code 1010))) (ucomissXmmXmmEffect (π.pc code 1010) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 65) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 158, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 55), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b156 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 1005) (movR64M64Effect (π.pc code 1005) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 1005) (ForAllInputs (DataLoadPre (π.pc code 1005) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1005) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1005) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 97, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b155 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 998) (movR64R64Effect (π.pc code 998) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 998) (fun s => s.RIP = (π.pc code 998)) (movR64R64Effect (π.pc code 998) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 999) (movR64R64Effect (π.pc code 999) 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 999) (fun s => s.RIP = (π.pc code 999)) (movR64R64Effect (π.pc code 999) 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 1000) (movR64M64Effect (π.pc code 1000) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 1000) (ForAllInputs (DataLoadPre (π.pc code 1000) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 1000) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 1000) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 1001) (xorR32R32Effect (π.pc code 1001) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 1001) (fun s => s.RIP = (π.pc code 1001)) (xorR32R32Effect (π.pc code 1001) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 1002) (addR64M64Effect (π.pc code 1002) 7 (.base 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[59, 55]
    (.letOp (n := 64) (.exec (π.pc code 1002) (ForAllInputs (DataLoadPre (π.pc code 1002) (fun s => AddrMode.addr (.base 0 (.d32 0x90)) s ((π.pc code 1002) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 1002) 7 (.base 0 (.d32 0x90))) (Reg.operands [.gpr 7, .gpr 0] [])) #v[59, 55]
    (.letOp (n := 65) (.exec (π.pc code 1003) (ForAllInputs (DataStorePre (π.pc code 1003) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 1003) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 1003) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 66) (.out (π.pc code 1004) (callEffect (fun _ => (π.sym "memset")) (π.pc code 1005)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 1004) (ForAllInputs (DataPushPre (π.pc code 1004))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 1005)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.const ⟨64, π.pc code 1005⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 66), (5, 5), (6, 61), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ { target := .local 156, kept := #v[], arity := rfl, guard := some (Fin.last 68) })))))))))))))))

@[cfg_block] noncomputable def b154 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 994) (movR32R32Effect (π.pc code 994) 3 10 3) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3] []) (.reg (.gpr 10))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 994) (fun s => s.RIP = (π.pc code 994)) (movR32R32Effect (π.pc code 994) 3 10 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 995) (xorR32R32Effect (π.pc code 995) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 995) (fun s => s.RIP = (π.pc code 995)) (xorR32R32Effect (π.pc code 995) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 996) (xorR32R32Effect (π.pc code 996) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 996) (fun s => s.RIP = (π.pc code 996)) (xorR32R32Effect (π.pc code 996) 2 6 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 88, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b153 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 991) (pxorXmmXmmEffect (π.pc code 991) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 991) (fun s => s.RIP = (π.pc code 991)) (pxorXmmXmmEffect (π.pc code 991) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 992) (xorR32R32Effect (π.pc code 992) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 992) (fun s => s.RIP = (π.pc code 992)) (xorR32R32Effect (π.pc code 992) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b152 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 986) (ForAllInputs (DataStorePre (π.pc code 986) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 986) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 986) 0 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 987) (movR64M64Effect (π.pc code 987) 12 (.base 7 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 987) (ForAllInputs (DataLoadPre (π.pc code 987) (fun s => AddrMode.addr (.base 7 (.d8 0x30)) s ((π.pc code 987) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 987) 12 (.base 7 (.d8 0x30))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.out (π.pc code 988) (leaR64Effect (π.pc code 988) 10 (.abs (some 8) 2 0x0)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 8] []) (.reg (.gpr 10))) #v[8]
    (.letOp (n := 59) (.exec (π.pc code 988) (fun s => s.RIP = (π.pc code 988)) (leaR64Effect (π.pc code 988) 10 (.abs (some 8) 2 0x0)) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 60) (.out (π.pc code 989) (cmpR32Imm8Effect (π.pc code 989) 4 9 0x2) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 61) (.out (π.pc code 989) (cmpR32Imm8Effect (π.pc code 989) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 62) (.exec (π.pc code 989) (fun s => s.RIP = (π.pc code 989)) (cmpR32Imm8Effect (π.pc code 989) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 63) (.pure (condOp 7)) #v[60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 58), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (16, 60), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 153, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 58), (11, 11), (12, 56), (13, 13), (14, 14), (15, 15), (16, 60), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b151 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 979) (movR64M64Effect (π.pc code 979) 7 (.sib 4 none 0 (.d32 0xd8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 979) (ForAllInputs (DataLoadPre (π.pc code 979) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s ((π.pc code 979) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 979) 7 (.sib 4 none 0 (.d32 0xd8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 980) (ForAllInputs (DataRmwPre (π.pc code 980) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 980) + BitVec.ofNat 64 9)) 8)) (addMImm8Effect (π.pc code 980) 9 64 (.sib 4 none 0 (.d32 0xb0)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 981) (movR64M64Effect (π.pc code 981) 0 (.sib 4 none 0 (.d32 0xb0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 981) (ForAllInputs (DataLoadPre (π.pc code 981) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 981) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 981) 0 (.sib 4 none 0 (.d32 0xb0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 982) (addR64R64Effect (π.pc code 982) 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 7] []) (.reg (.gpr 8))) #v[8, 55]
    (.letOp (n := 61) (.exec (π.pc code 982) (fun s => s.RIP = (π.pc code 982)) (addR64R64Effect (π.pc code 982) 8 7) (Reg.operands [.gpr 8, .gpr 7] [])) #v[8, 55]
    (.letOp (n := 62) (.out (π.pc code 983) (movR64M64Effect (π.pc code 983) 7 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 983) (ForAllInputs (DataLoadPre (π.pc code 983) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 983) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 983) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 984) (cmpMREffect (π.pc code 984) 3 32 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[58, 62]
    (.letOp (n := 65) (.out (π.pc code 984) (cmpMREffect (π.pc code 984) 3 32 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 7] []) (.flag .SF)) #v[58, 62]
    (.letOp (n := 66) (.out (π.pc code 984) (cmpMREffect (π.pc code 984) 3 32 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 7] []) (.flag .OF)) #v[58, 62]
    (.letOp (n := 67) (.exec (π.pc code 984) (ForAllInputs (DataLoadPre (π.pc code 984) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 984) + BitVec.ofNat 64 3)) 4)) (cmpMREffect (π.pc code 984) 3 32 0 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[58, 62]
    (.letOp (n := 68) (.pure (condOp 14)) #v[64, 65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 188, RegMap.args [(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 60), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 152, RegMap.args [(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 60), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b150 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 974) (movsxdR64R32Effect (π.pc code 974) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 974) (fun s => s.RIP = (π.pc code 974)) (movsxdR64R32Effect (π.pc code 974) 3 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 975) (leaR64Effect (π.pc code 975) 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 0] []) (.reg (.gpr 2))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 975) (fun s => s.RIP = (π.pc code 975)) (leaR64Effect (π.pc code 975) 2 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 976) (movssXmmM32Effect (π.pc code 976) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 976) (ForAllInputs (DataLoadPre (π.pc code 976) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 976) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 976) 4 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 977) (addssXmmM32Effect (π.pc code 977) 5 0 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[59, 39, 3, 55]
    (.letOp (n := 62) (.out (π.pc code 977) (addssXmmM32Effect (π.pc code 977) 5 0 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[59, 39, 3, 55]
    (.letOp (n := 63) (.exec (π.pc code 977) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 977) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 977) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 977) 5 0 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 3, .gpr 0] [])) #v[59, 39, 3, 55]
    (.letOp (n := 64) (.exec (π.pc code 978) (ForAllInputs (DataStorePre (π.pc code 978) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 978) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 978) 4 0 (.base 2 .none)) (Reg.operands [.xmm 0, .gpr 2] [])) #v[62, 57]
    (.terminate (.br ⟨.local 151, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b149 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 971) (movR32R32Effect (π.pc code 971) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 971) (fun s => s.RIP = (π.pc code 971)) (movR32R32Effect (π.pc code 971) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 972) (andR32Imm8Effect (π.pc code 972) 3 0 0xfe) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 972) (fun s => s.RIP = (π.pc code 972)) (andR32Imm8Effect (π.pc code 972) 3 0 0xfe) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 973) (addR32R32Effect (π.pc code 973) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[2, 57]
    (.letOp (n := 60) (.exec (π.pc code 973) (fun s => s.RIP = (π.pc code 973)) (addR32R32Effect (π.pc code 973) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.terminate (.br ⟨.local 150, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b148 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 965) (movqXmmM64Effect (π.pc code 965) 6 1 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 0] []) (.reg (.xmm 1))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 965) (ForAllInputs (DataLoadPre (π.pc code 965) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 965) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 965) 6 1 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 966) (movqXmmM64Effect (π.pc code 966) 5 0 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[3, 0]
    (.letOp (n := 58) (.exec (π.pc code 966) (ForAllInputs (DataLoadPre (π.pc code 966) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 966) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 966) 5 0 (.sib 3 (some 0) 2 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 59) (.out (π.pc code 967) (addpsXmmXmmEffect (π.pc code 967) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 967) (addpsXmmXmmEffect (π.pc code 967) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[57, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 967) (FpMasked (fun s => s.RIP = (π.pc code 967))) (addpsXmmXmmEffect (π.pc code 967) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 62) (.exec (π.pc code 968) (ForAllInputs (DataStorePre (π.pc code 968) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 968) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 968) 5 0 (.sib 14 (some 0) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[60, 14, 0]
    (.letOp (n := 63) (.out (π.pc code 969) (testR8Imm8LowEffect (π.pc code 969) 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 64) (.exec (π.pc code 969) (fun s => s.RIP = (π.pc code 969)) (testR8Imm8LowEffect (π.pc code 969) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 151, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 149, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b147 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 961) (subR32R32Effect (π.pc code 961) 2 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 2] []) (.reg (.gpr 7))) #v[7, 2]
    (.letOp (n := 56) (.exec (π.pc code 961) (fun s => s.RIP = (π.pc code 961)) (subR32R32Effect (π.pc code 961) 2 7 2) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 57) (.out (π.pc code 962) (movR32R32Effect (π.pc code 962) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 962) (fun s => s.RIP = (π.pc code 962)) (movR32R32Effect (π.pc code 962) 2 1 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 963) (cmpR32Imm8Effect (π.pc code 963) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 963) (fun s => s.RIP = (π.pc code 963)) (cmpR32Imm8Effect (π.pc code 963) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 150, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 148, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b146 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 955) (movR32M32LowEffect (π.pc code 955) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 955) (ForAllInputs (DataLoadPre (π.pc code 955) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 955) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 955) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 956) (movR32R32Effect (π.pc code 956) 2 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 956) (fun s => s.RIP = (π.pc code 956)) (movR32R32Effect (π.pc code 956) 2 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 957) (andR32Imm8Effect (π.pc code 957) 3 2 0xfc) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 957) (fun s => s.RIP = (π.pc code 957)) (andR32Imm8Effect (π.pc code 957) 3 2 0xfc) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 958) (movR32R32Effect (π.pc code 958) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 958) (fun s => s.RIP = (π.pc code 958)) (movR32R32Effect (π.pc code 958) 2 0 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 959) (cmpR32R32Effect (π.pc code 959) 2 2 7) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 7] []) (.flag .ZF)) #v[59, 55]
    (.letOp (n := 64) (.exec (π.pc code 959) (fun s => s.RIP = (π.pc code 959)) (cmpR32R32Effect (π.pc code 959) 2 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[59, 55]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 151, RegMap.args [(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 147, RegMap.args [(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b145 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 948) (movupsXmmM128Effect (π.pc code 948) 4 0 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 948) (ForAllInputs (DataLoadPre (π.pc code 948) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 948) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 948) 4 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.out (π.pc code 949) (movupsXmmM128Effect (π.pc code 949) 5 4 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 14, .gpr 0] []) (.reg (.xmm 4))) #v[14, 0]
    (.letOp (n := 58) (.exec (π.pc code 949) (ForAllInputs (DataLoadPre (π.pc code 949) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 949) + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect (π.pc code 949) 5 4 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 59) (.out (π.pc code 950) (addpsXmmXmmEffect (π.pc code 950) 3 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[55, 57, 39]
    (.letOp (n := 60) (.out (π.pc code 950) (addpsXmmXmmEffect (π.pc code 950) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[55, 57, 39]
    (.letOp (n := 61) (.exec (π.pc code 950) (FpMasked (fun s => s.RIP = (π.pc code 950))) (addpsXmmXmmEffect (π.pc code 950) 3 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[55, 57, 39]
    (.letOp (n := 62) (.exec (π.pc code 951) (ForAllInputs (DataStorePre (π.pc code 951) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 951) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 951) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[60, 14, 0]
    (.letOp (n := 63) (.out (π.pc code 952) (addR64Imm8Effect (π.pc code 952) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 952) (fun s => s.RIP = (π.pc code 952)) (addR64Imm8Effect (π.pc code 952) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.out (π.pc code 953) (cmpR64R64Effect (π.pc code 953) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 63]
    (.letOp (n := 66) (.exec (π.pc code 953) (fun s => s.RIP = (π.pc code 953)) (cmpR64R64Effect (π.pc code 953) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 63]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 145, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 146, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b144 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 944) (shrR32Effect (π.pc code 944) 3 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 944) (fun s => s.RIP = (π.pc code 944)) (shrR32Effect (π.pc code 944) 3 7 2) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 945) (xorR32R32Effect (π.pc code 945) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 945) (fun s => s.RIP = (π.pc code 945)) (xorR32R32Effect (π.pc code 945) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 946) (movR32R32Effect (π.pc code 946) 2 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 946) (fun s => s.RIP = (π.pc code 946)) (movR32R32Effect (π.pc code 946) 2 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 947) (shlR64Effect (π.pc code 947) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 947) (fun s => s.RIP = (π.pc code 947)) (shlR64Effect (π.pc code 947) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.terminate (.br ⟨.local 145, RegMap.args [(0, 57), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b143 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 942) (cmpR32Imm8Effect (π.pc code 942) 4 9 0x2) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 942) (cmpR32Imm8Effect (π.pc code 942) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 942) (fun s => s.RIP = (π.pc code 942)) (cmpR32Imm8Effect (π.pc code 942) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 214, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 144, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b142 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 937) (leaR64Effect (π.pc code 937) 2 (.base 3 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 937) (fun s => s.RIP = (π.pc code 937)) (leaR64Effect (π.pc code 937) 2 (.base 3 (.d8 0x4))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 938) (movR64R64Effect (π.pc code 938) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 938) (fun s => s.RIP = (π.pc code 938)) (movR64R64Effect (π.pc code 938) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 939) (subR64R64Effect (π.pc code 939) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 939) (fun s => s.RIP = (π.pc code 939)) (subR64R64Effect (π.pc code 939) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 940) (cmpR64Imm8Effect (π.pc code 940) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 940) (cmpR64Imm8Effect (π.pc code 940) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 940) (fun s => s.RIP = (π.pc code 940)) (cmpR64Imm8Effect (π.pc code 940) 0 0x8) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 176, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 143, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b141 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 928) (movR32M32LowEffect (π.pc code 928) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 928) (ForAllInputs (DataLoadPre (π.pc code 928) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 928) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 928) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 929) (movR32R32Effect (π.pc code 929) 3 11 9) (EffectPart.reads (.reg (.gpr 11)) [.gpr 9] []) (.reg (.gpr 11))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 929) (fun s => s.RIP = (π.pc code 929)) (movR32R32Effect (π.pc code 929) 3 11 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 930) (movR64M64Effect (π.pc code 930) 5 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 930) (ForAllInputs (DataLoadPre (π.pc code 930) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 930) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 930) 5 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 931) (movR64M64Effect (π.pc code 931) 8 (.sib 4 none 0 (.d32 0xb8))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 931) (ForAllInputs (DataLoadPre (π.pc code 931) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 931) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 931) 8 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 932) (movR64M64Effect (π.pc code 932) 13 (.sib 4 none 0 (.d32 0x100))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 932) (ForAllInputs (DataLoadPre (π.pc code 932) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s ((π.pc code 932) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 932) 13 (.sib 4 none 0 (.d32 0x100))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 933) (movR32M32Effect (π.pc code 933) 9 (.sib 4 none 0 (.d32 0xc0))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 933) (ForAllInputs (DataLoadPre (π.pc code 933) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 933) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 933) 9 (.sib 4 none 0 (.d32 0xc0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 934) (movssXmmM32Effect (π.pc code 934) 9 3 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.xmm 3)) [.gpr 4] []) (.reg (.xmm 3))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 934) (ForAllInputs (DataLoadPre (π.pc code 934) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s ((π.pc code 934) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 934) 9 3 (.sib 4 none 0 (.d32 0xc4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 935) (cmpR32Imm8Effect (π.pc code 935) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 935) (fun s => s.RIP = (π.pc code 935)) (cmpR32Imm8Effect (π.pc code 935) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 71) (.pure (condOp 4)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 176, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 65), (10, 10), (11, 57), (12, 12), (13, 63), (14, 14), (15, 15), (19, 69), (22, 22), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 142, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 59), (6, 6), (7, 55), (8, 61), (9, 65), (10, 10), (11, 57), (12, 12), (13, 63), (14, 14), (15, 15), (19, 69), (22, 22), (24, 24), (25, 25), (26, 67), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b140 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 925) (testR32R32Effect (π.pc code 925) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.out (π.pc code 925) (testR32R32Effect (π.pc code 925) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 925) (testR32R32Effect (π.pc code 925) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 925) (fun s => s.RIP = (π.pc code 925)) (testR32R32Effect (π.pc code 925) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.out (π.pc code 926) (movR32M32Effect (π.pc code 926) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 926) (ForAllInputs (DataLoadPre (π.pc code 926) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 926) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 926) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 209, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 141, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b139 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 916) (movR64M64Effect (π.pc code 916) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 916) (ForAllInputs (DataLoadPre (π.pc code 916) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 916) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 916) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 917) (movR32R32Effect (π.pc code 917) 3 8 12) (EffectPart.reads (.reg (.gpr 8)) [.gpr 12] []) (.reg (.gpr 8))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 917) (fun s => s.RIP = (π.pc code 917)) (movR32R32Effect (π.pc code 917) 3 8 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 918) (movR32R32Effect (π.pc code 918) 3 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13] []) (.reg (.gpr 1))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 918) (fun s => s.RIP = (π.pc code 918)) (movR32R32Effect (π.pc code 918) 3 1 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 919) (movR64M64Effect (π.pc code 919) 2 (.sib 4 none 0 (.d32 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 919) (ForAllInputs (DataLoadPre (π.pc code 919) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd0)) s ((π.pc code 919) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 919) 2 (.sib 4 none 0 (.d32 0xd0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 920) (movR64R64Effect (π.pc code 920) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 64) (.exec (π.pc code 920) (fun s => s.RIP = (π.pc code 920)) (movR64R64Effect (π.pc code 920) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 65) (.out (π.pc code 921) (movR64M64Effect (π.pc code 921) 3 (.base 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 921) (ForAllInputs (DataLoadPre (π.pc code 921) (fun s => AddrMode.addr (.base 0 (.d32 0x90)) s ((π.pc code 921) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 921) 3 (.base 0 (.d32 0x90))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 67) (.out (π.pc code 922) (addR64M64Effect (π.pc code 922) 2 (.base 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[61, 55]
    (.letOp (n := 68) (.exec (π.pc code 922) (ForAllInputs (DataLoadPre (π.pc code 922) (fun s => AddrMode.addr (.base 0 (.d8 0x68)) s ((π.pc code 922) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 922) 2 (.base 0 (.d8 0x68))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[61, 55]
    (.letOp (n := 69) (.out (π.pc code 923) (movR64R64Effect (π.pc code 923) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 923) (fun s => s.RIP = (π.pc code 923)) (movR64R64Effect (π.pc code 923) 7 3) (Reg.operands [.gpr 3] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 924) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 925)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 924) (ForAllInputs (DataPushPre (π.pc code 924))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 925)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 925⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 55), (1, 59), (2, 67), (3, 65), (4, 71), (5, 5), (6, 63), (7, 69), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 140, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b138 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 909) (movR32M32Effect (π.pc code 909) 13 (.sib 4 none 0 (.d32 0x110))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 909) (ForAllInputs (DataLoadPre (π.pc code 909) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s ((π.pc code 909) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 909) 13 (.sib 4 none 0 (.d32 0x110))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 910) (movR64M64Effect (π.pc code 910) 15 (.sib 4 none 0 (.d32 0xe0))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 910) (ForAllInputs (DataLoadPre (π.pc code 910) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s ((π.pc code 910) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 910) 15 (.sib 4 none 0 (.d32 0xe0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 911) (movR64R64Effect (π.pc code 911) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 911) (fun s => s.RIP = (π.pc code 911)) (movR64R64Effect (π.pc code 911) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.exec (π.pc code 912) (ForAllInputs (DataStorePre (π.pc code 912) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 912) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 912) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 62) (.out (π.pc code 913) (movR32R32Effect (π.pc code 913) 3 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 913) (fun s => s.RIP = (π.pc code 913)) (movR32R32Effect (π.pc code 913) 3 2 13) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 914) (movR64R64Effect (π.pc code 914) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 65) (.exec (π.pc code 914) (fun s => s.RIP = (π.pc code 914)) (movR64R64Effect (π.pc code 914) 7 15) (Reg.operands [.gpr 15] [])) #v[57]
    (.letOp (n := 66) (.out (π.pc code 915) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 916)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 915) (ForAllInputs (DataPushPre (π.pc code 915))) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 916)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.const ⟨64, π.pc code 916⟩) #v[]
    (.terminate (.call ⟨.fn "quantize", RegMap.args [(0, 0), (1, 1), (2, 62), (3, 3), (4, 66), (5, 5), (6, 59), (7, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ { target := .local 139, kept := #v[], arity := rfl, guard := some (Fin.last 68) })))))))))))))))

@[cfg_block] noncomputable def b137 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 907) (movR64M64Effect (π.pc code 907) 5 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 907) (ForAllInputs (DataLoadPre (π.pc code 907) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 907) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 907) 5 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 908) (movR32R32Effect (π.pc code 908) 3 9 13) (EffectPart.reads (.reg (.gpr 9)) [.gpr 13] []) (.reg (.gpr 9))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 908) (fun s => s.RIP = (π.pc code 908)) (movR32R32Effect (π.pc code 908) 3 9 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 138, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b136 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 896) (movssXmmM32Effect (π.pc code 896) 6 4 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.xmm 4)) [.gpr 4] []) (.reg (.xmm 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 896) (ForAllInputs (DataLoadPre (π.pc code 896) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 896) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 896) 6 4 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 897) (movapsXmmXmmEffect (π.pc code 897) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 897) (fun s => s.RIP = (π.pc code 897)) (movapsXmmXmmEffect (π.pc code 897) 3 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 59) (.out (π.pc code 898) (addssXmmXmmEffect (π.pc code 898) 4 1 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 898) (addssXmmXmmEffect (π.pc code 898) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.xmm 1))) #v[57, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 898) (FpMasked (fun s => s.RIP = (π.pc code 898))) (addssXmmXmmEffect (π.pc code 898) 4 1 4) (Reg.operands [.xmm 1, .xmm 4, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 899) (divssXmmXmmEffect (π.pc code 899) 4 4 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 60, 59]
    (.letOp (n := 63) (.out (π.pc code 899) (divssXmmXmmEffect (π.pc code 899) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.xmm 4))) #v[55, 60, 59]
    (.letOp (n := 64) (.exec (π.pc code 899) (FpMasked (fun s => s.RIP = (π.pc code 899))) (divssXmmXmmEffect (π.pc code 899) 4 4 1) (Reg.operands [.xmm 4, .xmm 1, .mxcsr] [])) #v[55, 60, 59]
    (.letOp (n := 65) (.out (π.pc code 900) (movapsXmmXmmEffect (π.pc code 900) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 4] []) (.reg (.xmm 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 900) (fun s => s.RIP = (π.pc code 900)) (movapsXmmXmmEffect (π.pc code 900) 3 0 4) (Reg.operands [.xmm 4] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 901) (movssXmmM32Effect (π.pc code 901) 6 4 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 4)) [.gpr 4] []) (.reg (.xmm 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 901) (ForAllInputs (DataLoadPre (π.pc code 901) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 901) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 901) 6 4 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 902) (mulssXmmXmmEffect (π.pc code 902) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[65, 67, 62]
    (.letOp (n := 70) (.out (π.pc code 902) (mulssXmmXmmEffect (π.pc code 902) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[65, 67, 62]
    (.letOp (n := 71) (.exec (π.pc code 902) (FpMasked (fun s => s.RIP = (π.pc code 902))) (mulssXmmXmmEffect (π.pc code 902) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[65, 67, 62]
    (.letOp (n := 72) (.out (π.pc code 903) (mulssXmmM32Effect (π.pc code 903) 5 0 (.base 5 (.d8 0xfc))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 5] []) (.reg (.mxcsr))) #v[70, 69, 5]
    (.letOp (n := 73) (.out (π.pc code 903) (mulssXmmM32Effect (π.pc code 903) 5 0 (.base 5 (.d8 0xfc))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 5] []) (.reg (.xmm 0))) #v[70, 69, 5]
    (.letOp (n := 74) (.exec (π.pc code 903) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 903) (fun s => AddrMode.addr (.base 5 (.d8 0xfc)) s ((π.pc code 903) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 903) 5 0 (.base 5 (.d8 0xfc))) (Reg.operands [.xmm 0, .mxcsr, .gpr 5] [])) #v[70, 69, 5]
    (.letOp (n := 75) (.exec (π.pc code 904) (ForAllInputs (DataStorePre (π.pc code 904) (fun s => AddrMode.addr (.base 15 (.d8 0xfc)) s ((π.pc code 904) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 904) 6 0 (.base 15 (.d8 0xfc))) (Reg.operands [.xmm 0, .gpr 15] [])) #v[73, 15]
    (.letOp (n := 76) (.out (π.pc code 905) (cmpR64R64Effect (π.pc code 905) 15 3) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 3] []) (.flag .ZF)) #v[15, 3]
    (.letOp (n := 77) (.exec (π.pc code 905) (fun s => s.RIP = (π.pc code 905)) (cmpR64R64Effect (π.pc code 905) 15 3) (Reg.operands [.gpr 15, .gpr 3] [])) #v[15, 3]
    (.letOp (n := 78) (.pure (condOp 5)) #v[76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 135, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 73), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 137, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 73), (24, 60), (25, 25), (26, 26), (27, 67), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b135 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 889) (movssXmmM32Effect (π.pc code 889) 5 4 (.base 15 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 15] []) (.reg (.xmm 4))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 889) (ForAllInputs (DataLoadPre (π.pc code 889) (fun s => AddrMode.addr (.base 15 .none) s ((π.pc code 889) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 889) 5 4 (.base 15 .none)) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 890) (addR64Imm8Effect (π.pc code 890) 15 0x4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 890) (fun s => s.RIP = (π.pc code 890)) (addR64Imm8Effect (π.pc code 890) 15 0x4) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 891) (addR64Imm8Effect (π.pc code 891) 5 0x4) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 891) (fun s => s.RIP = (π.pc code 891)) (addR64Imm8Effect (π.pc code 891) 5 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 892) (movapsXmmXmmEffect (π.pc code 892) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 4] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 892) (fun s => s.RIP = (π.pc code 892)) (movapsXmmXmmEffect (π.pc code 892) 3 0 4) (Reg.operands [.xmm 4] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 893) (xorpsXmmM128Effect (π.pc code 893) 7 0 (.rip (π.rel32 code 24))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 893) (ForAllInputs (DataAlignedLoadPre (π.pc code 893) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 893) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 893) 7 0 (.rip (π.rel32 code 24))) (Reg.operands [.xmm 0] [])) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 894) (ForAllInputs (DataStorePre (π.pc code 894) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 894) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 894) 6 4 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 4, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 66) (.out (π.pc code 895) (callEffect (fun _ => (π.sym "expf")) (π.pc code 896)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 895) (ForAllInputs (DataPushPre (π.pc code 895))) (callEffect (fun _ => (π.sym "expf")) (π.pc code 896)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.const ⟨64, π.pc code 896⟩) #v[]
    (.terminate (.call ⟨.fn "expf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 66), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ { target := .local 136, kept := #v[], arity := rfl, guard := some (Fin.last 68) })))))))))))))))

@[cfg_block] noncomputable def b134 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 880) (movR64M64Effect (π.pc code 880) 0 (.sib 4 none 0 (.d32 0xf8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 880) (ForAllInputs (DataLoadPre (π.pc code 880) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s ((π.pc code 880) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 880) 0 (.sib 4 none 0 (.d32 0xf8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 881) (movssXmmM32Effect (π.pc code 881) 8 2 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 881) (ForAllInputs (DataLoadPre (π.pc code 881) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 881) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 881) 8 2 (.rip (π.rel32 code 23))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 882) (movR64R64Effect (π.pc code 882) 13 5) (EffectPart.reads (.reg (.gpr 13)) [.gpr 5] []) (.reg (.gpr 13))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 882) (fun s => s.RIP = (π.pc code 882)) (movR64R64Effect (π.pc code 882) 13 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.exec (π.pc code 883) (ForAllInputs (DataStorePre (π.pc code 883) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 883) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 883) 5 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 62) (.out (π.pc code 884) (leaR64Effect (π.pc code 884) 3 (.sib 5 (some 0) 0 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 5, .gpr 0] []) (.reg (.gpr 3))) #v[5, 55]
    (.letOp (n := 63) (.exec (π.pc code 884) (fun s => s.RIP = (π.pc code 884)) (leaR64Effect (π.pc code 884) 3 (.sib 5 (some 0) 0 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 55]
    (.letOp (n := 64) (.exec (π.pc code 885) (ForAllInputs (DataStorePre (π.pc code 885) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 885) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 885) 6 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 65) (.out (π.pc code 886) (movR64R64Effect (π.pc code 886) 5 15) (EffectPart.reads (.reg (.gpr 5)) [.gpr 15] []) (.reg (.gpr 5))) #v[15]
    (.letOp (n := 66) (.exec (π.pc code 886) (fun s => s.RIP = (π.pc code 886)) (movR64R64Effect (π.pc code 886) 5 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 67) (.out (π.pc code 887) (movR64R64Effect (π.pc code 887) 15 13) (EffectPart.reads (.reg (.gpr 15)) [.gpr 13] []) (.reg (.gpr 15))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 887) (fun s => s.RIP = (π.pc code 887)) (movR64R64Effect (π.pc code 887) 15 13) (Reg.operands [.gpr 13] [])) #v[59]
    (.letOp (n := 69) (.out (π.pc code 888) (movR32R32Effect (π.pc code 888) 3 13 9) (EffectPart.reads (.reg (.gpr 13)) [.gpr 9] []) (.reg (.gpr 13))) #v[9]
    (.letOp (n := 70) (.exec (π.pc code 888) (fun s => s.RIP = (π.pc code 888)) (movR32R32Effect (π.pc code 888) 3 13 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.terminate (.br ⟨.local 135, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 62), (4, 4), (5, 65), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 69), (14, 14), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b133 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 877) (testR32R32Effect (π.pc code 877) 2 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.out (π.pc code 877) (testR32R32Effect (π.pc code 877) 2 3 3) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 3] []) (.flag .SF)) #v[3, 3]
    (.letOp (n := 57) (.out (π.pc code 877) (testR32R32Effect (π.pc code 877) 2 3 3) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 3] []) (.flag .OF)) #v[3, 3]
    (.letOp (n := 58) (.exec (π.pc code 877) (fun s => s.RIP = (π.pc code 877)) (testR32R32Effect (π.pc code 877) 2 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 59) (.out (π.pc code 878) (movR32M32Effect (π.pc code 878) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 878) (ForAllInputs (DataLoadPre (π.pc code 878) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 878) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 878) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 138, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 134, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b132 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 868) (movR64M64Effect (π.pc code 868) 15 (.base 3 (.d32 0xa8))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 3] []) (.reg (.gpr 15))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 868) (ForAllInputs (DataLoadPre (π.pc code 868) (fun s => AddrMode.addr (.base 3 (.d32 0xa8)) s ((π.pc code 868) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 868) 15 (.base 3 (.d32 0xa8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 869) (movR64M64Effect (π.pc code 869) 2 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 869) (ForAllInputs (DataLoadPre (π.pc code 869) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 869) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 869) 2 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 870) (movR32R32Effect (π.pc code 870) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 870) (fun s => s.RIP = (π.pc code 870)) (movR32R32Effect (π.pc code 870) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 871) (movR32M32LowEffect (π.pc code 871) 3 (.sib 4 none 0 (.d32 0x110))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 871) (ForAllInputs (DataLoadPre (π.pc code 871) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s ((π.pc code 871) + BitVec.ofNat 64 7)) 4)) (movR32M32LowEffect (π.pc code 871) 3 (.sib 4 none 0 (.d32 0x110))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 872) (movR64M64Effect (π.pc code 872) 6 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 872) (ForAllInputs (DataLoadPre (π.pc code 872) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 872) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 872) 6 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 873) (addR64R64Effect (π.pc code 873) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13] []) (.reg (.gpr 2))) #v[57, 13]
    (.letOp (n := 66) (.exec (π.pc code 873) (fun s => s.RIP = (π.pc code 873)) (addR64R64Effect (π.pc code 873) 2 13) (Reg.operands [.gpr 2, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 67) (.out (π.pc code 874) (movR64R64Effect (π.pc code 874) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 874) (fun s => s.RIP = (π.pc code 874)) (movR64R64Effect (π.pc code 874) 7 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 69) (.out (π.pc code 875) (movR32R32Effect (π.pc code 875) 3 8 3) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[61]
    (.letOp (n := 70) (.exec (π.pc code 875) (fun s => s.RIP = (π.pc code 875)) (movR32R32Effect (π.pc code 875) 3 8 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 71) (.out (π.pc code 876) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 877)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 876) (ForAllInputs (DataPushPre (π.pc code 876))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 877)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 877⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 59), (2, 65), (3, 61), (4, 71), (5, 5), (6, 63), (7, 67), (8, 69), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 133, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b131 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 857) (movR64M64Effect (π.pc code 857) 3 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 857) (ForAllInputs (DataLoadPre (π.pc code 857) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 857) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 857) 3 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 858) (movR64R64Effect (π.pc code 858) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 858) (fun s => s.RIP = (π.pc code 858)) (movR64R64Effect (π.pc code 858) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 859) (movR32R32Effect (π.pc code 859) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 859) (fun s => s.RIP = (π.pc code 859)) (movR32R32Effect (π.pc code 859) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 860) (movR64M64Effect (π.pc code 860) 13 (.sib 4 none 0 (.d32 0xd0))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 860) (ForAllInputs (DataLoadPre (π.pc code 860) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd0)) s ((π.pc code 860) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 860) 13 (.sib 4 none 0 (.d32 0xd0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 861) (movR32M32Effect (π.pc code 861) 8 (.sib 4 none 0 (.d32 0x110))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 861) (ForAllInputs (DataLoadPre (π.pc code 861) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s ((π.pc code 861) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 861) 8 (.sib 4 none 0 (.d32 0x110))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 862) (ForAllInputs (DataStorePre (π.pc code 862) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 862) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 862) 15 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 15, .gpr 4] [])) #v[15, 4]
    (.letOp (n := 66) (.out (π.pc code 863) (movR64M64Effect (π.pc code 863) 5 (.base 3 (.d32 0xa0))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 863) (ForAllInputs (DataLoadPre (π.pc code 863) (fun s => AddrMode.addr (.base 3 (.d32 0xa0)) s ((π.pc code 863) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 863) 5 (.base 3 (.d32 0xa0))) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 68) (.out (π.pc code 864) (movR64M64Effect (π.pc code 864) 2 (.base 3 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 69) (.exec (π.pc code 864) (ForAllInputs (DataLoadPre (π.pc code 864) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 864) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 864) 2 (.base 3 (.d8 0x60))) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 70) (.out (π.pc code 865) (movR64R64Effect (π.pc code 865) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 71) (.exec (π.pc code 865) (fun s => s.RIP = (π.pc code 865)) (movR64R64Effect (π.pc code 865) 7 5) (Reg.operands [.gpr 5] [])) #v[66]
    (.letOp (n := 72) (.out (π.pc code 866) (addR64R64Effect (π.pc code 866) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13] []) (.reg (.gpr 2))) #v[68, 61]
    (.letOp (n := 73) (.exec (π.pc code 866) (fun s => s.RIP = (π.pc code 866)) (addR64R64Effect (π.pc code 866) 2 13) (Reg.operands [.gpr 2, .gpr 13] [])) #v[68, 61]
    (.letOp (n := 74) (.out (π.pc code 867) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 868)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 75) (.exec (π.pc code 867) (ForAllInputs (DataPushPre (π.pc code 867))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 868)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 76) (.const ⟨64, π.pc code 868⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 59), (2, 72), (3, 55), (4, 74), (5, 66), (6, 57), (7, 70), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 61), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ { target := .local 132, kept := #v[], arity := rfl, guard := some (Fin.last 76) })))))))))))))))))))))))

@[cfg_block] noncomputable def b130 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 851) (movR64M64Effect (π.pc code 851) 15 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 851) (ForAllInputs (DataLoadPre (π.pc code 851) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 851) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 851) 15 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 852) (movR64R64Effect (π.pc code 852) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 852) (fun s => s.RIP = (π.pc code 852)) (movR64R64Effect (π.pc code 852) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 853) (movR32R32Effect (π.pc code 853) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 853) (fun s => s.RIP = (π.pc code 853)) (movR32R32Effect (π.pc code 853) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 854) (ForAllInputs (DataStorePre (π.pc code 854) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 854) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 854) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 62) (.out (π.pc code 855) (movR64R64Effect (π.pc code 855) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 855) (fun s => s.RIP = (π.pc code 855)) (movR64R64Effect (π.pc code 855) 7 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 856) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 857)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 856) (ForAllInputs (DataPushPre (π.pc code 856))) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 857)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 857⟩) #v[]
    (.terminate (.call ⟨.fn "quantize", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 64), (5, 5), (6, 57), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 131, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b129 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 845) (cdqeEffect (π.pc code 845) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 845) (fun s => s.RIP = (π.pc code 845)) (cdqeEffect (π.pc code 845) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 846) (movR64M64Effect (π.pc code 846) 7 (.sib 4 none 0 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 846) (ForAllInputs (DataLoadPre (π.pc code 846) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((π.pc code 846) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 846) 7 (.sib 4 none 0 (.d32 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 847) (mulssXmmM32Effect (π.pc code 847) 6 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 14, .gpr 0] []) (.reg (.mxcsr))) #v[25, 39, 14, 55]
    (.letOp (n := 60) (.out (π.pc code 847) (mulssXmmM32Effect (π.pc code 847) 6 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 14, .gpr 0] []) (.reg (.xmm 2))) #v[25, 39, 14, 55]
    (.letOp (n := 61) (.exec (π.pc code 847) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 847) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 847) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 847) 6 2 (.sib 14 (some 0) 2 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 14, .gpr 0] [])) #v[25, 39, 14, 55]
    (.letOp (n := 62) (.out (π.pc code 848) (leaR64Effect (π.pc code 848) 2 (.sib 5 (some 0) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 0] []) (.reg (.gpr 2))) #v[5, 55]
    (.letOp (n := 63) (.exec (π.pc code 848) (fun s => s.RIP = (π.pc code 848)) (leaR64Effect (π.pc code 848) 2 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 55]
    (.letOp (n := 64) (.out (π.pc code 849) (mulssXmmM32Effect (π.pc code 849) 5 2 (.sib 2 (some 7) 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 2, .gpr 7] []) (.reg (.mxcsr))) #v[60, 59, 62, 57]
    (.letOp (n := 65) (.out (π.pc code 849) (mulssXmmM32Effect (π.pc code 849) 5 2 (.sib 2 (some 7) 0 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 2, .gpr 7] []) (.reg (.xmm 2))) #v[60, 59, 62, 57]
    (.letOp (n := 66) (.exec (π.pc code 849) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 849) (fun s => AddrMode.addr (.sib 2 (some 7) 0 .none) s ((π.pc code 849) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 849) 5 2 (.sib 2 (some 7) 0 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 2, .gpr 7] [])) #v[60, 59, 62, 57]
    (.letOp (n := 67) (.exec (π.pc code 850) (ForAllInputs (DataStorePre (π.pc code 850) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 850) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 850) 5 2 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 2, .gpr 3, .gpr 0] [])) #v[65, 3, 55]
    (.terminate (.br ⟨.local 130, RegMap.args [(0, 55), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b128 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 843) (andR32Imm8Effect (π.pc code 843) 3 2 0xfe) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 843) (fun s => s.RIP = (π.pc code 843)) (andR32Imm8Effect (π.pc code 843) 3 2 0xfe) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 844) (addR32R32Effect (π.pc code 844) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 844) (fun s => s.RIP = (π.pc code 844)) (addR32R32Effect (π.pc code 844) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 55]
    (.terminate (.br ⟨.local 129, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b127 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 830) (movqXmmM64Effect (π.pc code 830) 6 1 (.sib 14 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 1] []) (.reg (.xmm 1))) #v[14, 1]
    (.letOp (n := 56) (.exec (π.pc code 830) (ForAllInputs (DataLoadPre (π.pc code 830) (fun s => AddrMode.addr (.sib 14 (some 1) 2 .none) s ((π.pc code 830) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 830) 6 1 (.sib 14 (some 1) 2 .none)) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 57) (.out (π.pc code 831) (movapsXmmXmmEffect (π.pc code 831) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 831) (fun s => s.RIP = (π.pc code 831)) (movapsXmmXmmEffect (π.pc code 831) 3 0 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 832) (movR64M64Effect (π.pc code 832) 7 (.sib 4 none 0 (.d32 0xb8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 832) (ForAllInputs (DataLoadPre (π.pc code 832) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 832) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 832) 7 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 833) (shufpsXmmXmmImm8Effect (π.pc code 833) 4 0 0 0xe0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 833) (fun s => s.RIP = (π.pc code 833)) (shufpsXmmXmmImm8Effect (π.pc code 833) 4 0 0 0xe0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 834) (movqXmmXmmEffect (π.pc code 834) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 834) (fun s => s.RIP = (π.pc code 834)) (movqXmmXmmEffect (π.pc code 834) 4 0 0) (Reg.operands [.xmm 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 835) (mulpsXmmXmmEffect (π.pc code 835) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 63, 39]
    (.letOp (n := 66) (.out (π.pc code 835) (mulpsXmmXmmEffect (π.pc code 835) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 63, 39]
    (.letOp (n := 67) (.exec (π.pc code 835) (FpMasked (fun s => s.RIP = (π.pc code 835))) (mulpsXmmXmmEffect (π.pc code 835) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 63, 39]
    (.letOp (n := 68) (.out (π.pc code 836) (leaR64Effect (π.pc code 836) 6 (.sib 7 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7, .gpr 1] []) (.reg (.gpr 6))) #v[59, 1]
    (.letOp (n := 69) (.exec (π.pc code 836) (fun s => s.RIP = (π.pc code 836)) (leaR64Effect (π.pc code 836) 6 (.sib 7 (some 1) 0 .none)) (Reg.operands [.gpr 7, .gpr 1] [])) #v[59, 1]
    (.letOp (n := 70) (.out (π.pc code 837) (movqXmmM64Effect (π.pc code 837) 6 0 (.sib 5 (some 6) 2 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 5, .gpr 6] []) (.reg (.xmm 0))) #v[5, 68]
    (.letOp (n := 71) (.exec (π.pc code 837) (ForAllInputs (DataLoadPre (π.pc code 837) (fun s => AddrMode.addr (.sib 5 (some 6) 2 (.d8 0x0)) s ((π.pc code 837) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 837) 6 0 (.sib 5 (some 6) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 6] [])) #v[5, 68]
    (.letOp (n := 72) (.out (π.pc code 838) (movqXmmXmmEffect (π.pc code 838) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[66]
    (.letOp (n := 73) (.exec (π.pc code 838) (fun s => s.RIP = (π.pc code 838)) (movqXmmXmmEffect (π.pc code 838) 4 1 1) (Reg.operands [.xmm 1] [])) #v[66]
    (.letOp (n := 74) (.out (π.pc code 839) (mulpsXmmXmmEffect (π.pc code 839) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[70, 72, 65]
    (.letOp (n := 75) (.out (π.pc code 839) (mulpsXmmXmmEffect (π.pc code 839) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[70, 72, 65]
    (.letOp (n := 76) (.exec (π.pc code 839) (FpMasked (fun s => s.RIP = (π.pc code 839))) (mulpsXmmXmmEffect (π.pc code 839) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[70, 72, 65]
    (.letOp (n := 77) (.exec (π.pc code 840) (ForAllInputs (DataStorePre (π.pc code 840) (fun s => AddrMode.addr (.sib 3 (some 1) 2 .none) s ((π.pc code 840) + BitVec.ofNat 64 4)) 8)) (movlpsM64XmmEffect (π.pc code 840) 4 0 (.sib 3 (some 1) 2 .none)) (Reg.operands [.xmm 0, .gpr 3, .gpr 1] [])) #v[75, 3, 1]
    (.letOp (n := 78) (.out (π.pc code 841) (testR8Imm8LowEffect (π.pc code 841) 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 79) (.exec (π.pc code 841) (fun s => s.RIP = (π.pc code 841)) (testR8Imm8LowEffect (π.pc code 841) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 80) (.pure (condOp 4)) #v[78]
    (.terminate (.condBr (Fin.last 80) ⟨.local 130, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 78), (22, 22), (23, 75), (24, 72), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩ ⟨.local 128, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 68), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 78), (22, 22), (23, 75), (24, 72), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b126 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 826) (movR32R32Effect (π.pc code 826) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 826) (fun s => s.RIP = (π.pc code 826)) (movR32R32Effect (π.pc code 826) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 827) (subR32R32Effect (π.pc code 827) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 827) (fun s => s.RIP = (π.pc code 827)) (subR32R32Effect (π.pc code 827) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 828) (cmpR32Imm8Effect (π.pc code 828) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 828) (fun s => s.RIP = (π.pc code 828)) (cmpR32Imm8Effect (π.pc code 828) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 129, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 127, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 821) (movR32R32Effect (π.pc code 821) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 821) (fun s => s.RIP = (π.pc code 821)) (movR32R32Effect (π.pc code 821) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 822) (andR32Imm8Effect (π.pc code 822) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 822) (fun s => s.RIP = (π.pc code 822)) (andR32Imm8Effect (π.pc code 822) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 823) (movR32R32Effect (π.pc code 823) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 823) (fun s => s.RIP = (π.pc code 823)) (movR32R32Effect (π.pc code 823) 2 1 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 824) (cmpR32R32Effect (π.pc code 824) 3 0 12) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[57, 12]
    (.letOp (n := 62) (.exec (π.pc code 824) (fun s => s.RIP = (π.pc code 824)) (cmpR32R32Effect (π.pc code 824) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 130, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 126, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 813) (movupsXmmM128Effect (π.pc code 813) 5 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 813) (ForAllInputs (DataLoadPre (π.pc code 813) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 813) + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect (π.pc code 813) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 814) (movupsXmmM128Effect (π.pc code 814) 4 4 (.sib 1 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 1, .gpr 0] []) (.reg (.xmm 4))) #v[1, 0]
    (.letOp (n := 58) (.exec (π.pc code 814) (ForAllInputs (DataLoadPre (π.pc code 814) (fun s => AddrMode.addr (.sib 1 (some 0) 0 .none) s ((π.pc code 814) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 814) 4 4 (.sib 1 (some 0) 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 59) (.out (π.pc code 815) (mulpsXmmXmmEffect (π.pc code 815) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 815) (mulpsXmmXmmEffect (π.pc code 815) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 815) (FpMasked (fun s => s.RIP = (π.pc code 815))) (mulpsXmmXmmEffect (π.pc code 815) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 816) (mulpsXmmXmmEffect (π.pc code 816) 3 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 816) (mulpsXmmXmmEffect (π.pc code 816) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 816) (FpMasked (fun s => s.RIP = (π.pc code 816))) (mulpsXmmXmmEffect (π.pc code 816) 3 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[60, 57, 59]
    (.letOp (n := 65) (.exec (π.pc code 817) (ForAllInputs (DataStorePre (π.pc code 817) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 817) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 817) 4 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 3, .gpr 0] [])) #v[63, 3, 0]
    (.letOp (n := 66) (.out (π.pc code 818) (addR64Imm8Effect (π.pc code 818) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 818) (fun s => s.RIP = (π.pc code 818)) (addR64Imm8Effect (π.pc code 818) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.out (π.pc code 819) (cmpR64R64Effect (π.pc code 819) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 66]
    (.letOp (n := 69) (.exec (π.pc code 819) (fun s => s.RIP = (π.pc code 819)) (cmpR64R64Effect (π.pc code 819) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 66]
    (.letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 124, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 125, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 806) (movR32R32Effect (π.pc code 806) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 806) (fun s => s.RIP = (π.pc code 806)) (movR32R32Effect (π.pc code 806) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 807) (movapsXmmXmmEffect (π.pc code 807) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 807) (fun s => s.RIP = (π.pc code 807)) (movapsXmmXmmEffect (π.pc code 807) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 808) (leaR64Effect (π.pc code 808) 1 (.sib 5 (some 7) 0 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5, .gpr 7] []) (.reg (.gpr 1))) #v[5, 7]
    (.letOp (n := 60) (.exec (π.pc code 808) (fun s => s.RIP = (π.pc code 808)) (leaR64Effect (π.pc code 808) 1 (.sib 5 (some 7) 0 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 7] [])) #v[5, 7]
    (.letOp (n := 61) (.out (π.pc code 809) (xorR32R32Effect (π.pc code 809) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 809) (fun s => s.RIP = (π.pc code 809)) (xorR32R32Effect (π.pc code 809) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 810) (shrR32Effect (π.pc code 810) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 810) (fun s => s.RIP = (π.pc code 810)) (shrR32Effect (π.pc code 810) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 811) (shufpsXmmXmmImm8Effect (π.pc code 811) 4 1 1 0x0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[57, 57]
    (.letOp (n := 66) (.exec (π.pc code 811) (fun s => s.RIP = (π.pc code 811)) (shufpsXmmXmmImm8Effect (π.pc code 811) 4 1 1 0x0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[57, 57]
    (.letOp (n := 67) (.out (π.pc code 812) (shlR64Effect (π.pc code 812) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 812) (fun s => s.RIP = (π.pc code 812)) (shlR64Effect (π.pc code 812) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.terminate (.br ⟨.local 124, RegMap.args [(0, 61), (1, 59), (2, 67), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 65), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 804) (cmpMImm8Effect (π.pc code 804) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 804) (cmpMImm8Effect (π.pc code 804) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 804) (ForAllInputs (DataLoadPre (π.pc code 804) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 804) + BitVec.ofNat 64 8)) 4)) (cmpMImm8Effect (π.pc code 804) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 211, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 123, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 799) (leaR64Effect (π.pc code 799) 2 (.base 14 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 799) (fun s => s.RIP = (π.pc code 799)) (leaR64Effect (π.pc code 799) 2 (.base 14 (.d8 0x4))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 800) (movR64R64Effect (π.pc code 800) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 800) (fun s => s.RIP = (π.pc code 800)) (movR64R64Effect (π.pc code 800) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 801) (subR64R64Effect (π.pc code 801) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 801) (fun s => s.RIP = (π.pc code 801)) (subR64R64Effect (π.pc code 801) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 802) (cmpR64Imm8Effect (π.pc code 802) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 802) (cmpR64Imm8Effect (π.pc code 802) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 802) (fun s => s.RIP = (π.pc code 802)) (cmpR64Imm8Effect (π.pc code 802) 0 0x8) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 167, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 122, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 793) (movR64M64Effect (π.pc code 793) 7 (.sib 4 none 0 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 793) (ForAllInputs (DataLoadPre (π.pc code 793) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((π.pc code 793) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 793) 7 (.sib 4 none 0 (.d32 0xc8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 794) (movR64R64Effect (π.pc code 794) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 794) (fun s => s.RIP = (π.pc code 794)) (movR64R64Effect (π.pc code 794) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 795) (leaR64Effect (π.pc code 795) 2 (.sib 5 (some 7) 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 7] []) (.reg (.gpr 2))) #v[5, 55]
    (.letOp (n := 60) (.exec (π.pc code 795) (fun s => s.RIP = (π.pc code 795)) (leaR64Effect (π.pc code 795) 2 (.sib 5 (some 7) 0 (.d8 0x4))) (Reg.operands [.gpr 5, .gpr 7] [])) #v[5, 55]
    (.letOp (n := 61) (.out (π.pc code 796) (subR64R64Effect (π.pc code 796) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 796) (fun s => s.RIP = (π.pc code 796)) (subR64R64Effect (π.pc code 796) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 59]
    (.letOp (n := 63) (.out (π.pc code 797) (cmpR64Imm8Effect (π.pc code 797) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 797) (cmpR64Imm8Effect (π.pc code 797) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 797) (fun s => s.RIP = (π.pc code 797)) (cmpR64Imm8Effect (π.pc code 797) 0 0x8) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 6)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 167, RegMap.args [(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 63), (19, 64), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 121, RegMap.args [(0, 61), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 63), (19, 64), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 790) (sqrtssXmmXmmEffect (π.pc code 790) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 790) (sqrtssXmmXmmEffect (π.pc code 790) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 790) (FpMasked (fun s => s.RIP = (π.pc code 790))) (sqrtssXmmXmmEffect (π.pc code 790) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 791) (movssXmmM32Effect (π.pc code 791) 8 2 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 791) (ForAllInputs (DataLoadPre (π.pc code 791) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 791) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 791) 8 2 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 792) (divssXmmXmmEffect (π.pc code 792) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 56, 55]
    (.letOp (n := 61) (.out (π.pc code 792) (divssXmmXmmEffect (π.pc code 792) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[58, 56, 55]
    (.letOp (n := 62) (.exec (π.pc code 792) (FpMasked (fun s => s.RIP = (π.pc code 792))) (divssXmmXmmEffect (π.pc code 792) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[58, 56, 55]
    (.terminate (.br ⟨.local 120, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 56), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 782) (movssXmmM32Effect (π.pc code 782) 7 0 (.sib 14 (some 2) 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 2] []) (.reg (.xmm 0))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 782) (ForAllInputs (DataLoadPre (π.pc code 782) (fun s => AddrMode.addr (.sib 14 (some 2) 0 (.d8 0x8)) s ((π.pc code 782) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 782) 7 0 (.sib 14 (some 2) 0 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.letOp (n := 57) (.out (π.pc code 783) (mulssXmmXmmEffect (π.pc code 783) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 783) (mulssXmmXmmEffect (π.pc code 783) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 59) (.exec (π.pc code 783) (FpMasked (fun s => s.RIP = (π.pc code 783))) (mulssXmmXmmEffect (π.pc code 783) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 784) (addssXmmXmmEffect (π.pc code 784) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[58, 24, 57]
    (.letOp (n := 61) (.out (π.pc code 784) (addssXmmXmmEffect (π.pc code 784) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[58, 24, 57]
    (.letOp (n := 62) (.exec (π.pc code 784) (FpMasked (fun s => s.RIP = (π.pc code 784))) (addssXmmXmmEffect (π.pc code 784) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[58, 24, 57]
    (.letOp (n := 63) (.out (π.pc code 785) (pxorXmmXmmEffect (π.pc code 785) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 64) (.exec (π.pc code 785) (fun s => s.RIP = (π.pc code 785)) (pxorXmmXmmEffect (π.pc code 785) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 65) (.out (π.pc code 786) (divssXmmM32Effect (π.pc code 786) 9 0 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[61, 60, 4]
    (.letOp (n := 66) (.out (π.pc code 786) (divssXmmM32Effect (π.pc code 786) 9 0 (.sib 4 none 0 (.d32 0xc4))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[61, 60, 4]
    (.letOp (n := 67) (.exec (π.pc code 786) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 786) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s ((π.pc code 786) + BitVec.ofNat 64 9)) 4))) (divssXmmM32Effect (π.pc code 786) 9 0 (.sib 4 none 0 (.d32 0xc4))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[61, 60, 4]
    (.letOp (n := 68) (.out (π.pc code 787) (addssXmmM32Effect (π.pc code 787) 8 0 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[66, 65]
    (.letOp (n := 69) (.out (π.pc code 787) (addssXmmM32Effect (π.pc code 787) 8 0 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[66, 65]
    (.letOp (n := 70) (.exec (π.pc code 787) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 787) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 787) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 787) 8 0 (.rip (π.rel32 code 18))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[66, 65]
    (.letOp (n := 71) (.out (π.pc code 788) (ucomissXmmXmmEffect (π.pc code 788) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 69, 68]
    (.letOp (n := 72) (.out (π.pc code 788) (ucomissXmmXmmEffect (π.pc code 788) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[63, 69, 68]
    (.letOp (n := 73) (.out (π.pc code 788) (ucomissXmmXmmEffect (π.pc code 788) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[63, 69, 68]
    (.letOp (n := 74) (.exec (π.pc code 788) (FpMasked (fun s => s.RIP = (π.pc code 788))) (ucomissXmmXmmEffect (π.pc code 788) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[63, 69, 68]
    (.letOp (n := 75) (.pure (condOp 7)) #v[72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 171, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 72), (19, 73), (22, 22), (23, 69), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 119, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 72), (19, 73), (22, 22), (23, 69), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 71), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 776) (movssXmmM32Effect (π.pc code 776) 7 1 (.sib 14 (some 2) 0 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 2] []) (.reg (.xmm 1))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 776) (ForAllInputs (DataLoadPre (π.pc code 776) (fun s => AddrMode.addr (.sib 14 (some 2) 0 (.d8 0x4)) s ((π.pc code 776) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 776) 7 1 (.sib 14 (some 2) 0 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.letOp (n := 57) (.out (π.pc code 777) (addR32Imm8Effect (π.pc code 777) 3 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 777) (fun s => s.RIP = (π.pc code 777)) (addR32Imm8Effect (π.pc code 777) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 778) (mulssXmmXmmEffect (π.pc code 778) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 778) (mulssXmmXmmEffect (π.pc code 778) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[55, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 778) (FpMasked (fun s => s.RIP = (π.pc code 778))) (mulssXmmXmmEffect (π.pc code 778) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 779) (addssXmmXmmEffect (π.pc code 779) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 23, 59]
    (.letOp (n := 63) (.out (π.pc code 779) (addssXmmXmmEffect (π.pc code 779) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 23, 59]
    (.letOp (n := 64) (.exec (π.pc code 779) (FpMasked (fun s => s.RIP = (π.pc code 779))) (addssXmmXmmEffect (π.pc code 779) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 23, 59]
    (.letOp (n := 65) (.out (π.pc code 780) (cmpR32R32Effect (π.pc code 780) 3 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 57]
    (.letOp (n := 66) (.out (π.pc code 780) (cmpR32R32Effect (π.pc code 780) 3 12 0) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 0] []) (.flag .SF)) #v[12, 57]
    (.letOp (n := 67) (.out (π.pc code 780) (cmpR32R32Effect (π.pc code 780) 3 12 0) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 0] []) (.flag .OF)) #v[12, 57]
    (.letOp (n := 68) (.exec (π.pc code 780) (fun s => s.RIP = (π.pc code 780)) (cmpR32R32Effect (π.pc code 780) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 57]
    (.letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 170, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 118, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 23), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 768) (movsxdR64R32Effect (π.pc code 768) 3 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 768) (fun s => s.RIP = (π.pc code 768)) (movsxdR64R32Effect (π.pc code 768) 3 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 769) (movssXmmM32Effect (π.pc code 769) 6 0 (.sib 14 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 1] []) (.reg (.xmm 0))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 769) (ForAllInputs (DataLoadPre (π.pc code 769) (fun s => AddrMode.addr (.sib 14 (some 1) 2 .none) s ((π.pc code 769) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 769) 6 0 (.sib 14 (some 1) 2 .none)) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 770) (leaR64Effect (π.pc code 770) 2 (.abs (some 1) 2 0x0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 770) (fun s => s.RIP = (π.pc code 770)) (leaR64Effect (π.pc code 770) 2 (.abs (some 1) 2 0x0)) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 771) (leaR32Effect (π.pc code 771) 3 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 771) (fun s => s.RIP = (π.pc code 771)) (leaR32Effect (π.pc code 771) 3 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 772) (mulssXmmXmmEffect (π.pc code 772) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 772) (mulssXmmXmmEffect (π.pc code 772) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[57, 57, 39]
    (.letOp (n := 65) (.exec (π.pc code 772) (FpMasked (fun s => s.RIP = (π.pc code 772))) (mulssXmmXmmEffect (π.pc code 772) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[57, 57, 39]
    (.letOp (n := 66) (.out (π.pc code 773) (addssXmmXmmEffect (π.pc code 773) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[64, 24, 63]
    (.letOp (n := 67) (.out (π.pc code 773) (addssXmmXmmEffect (π.pc code 773) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[64, 24, 63]
    (.letOp (n := 68) (.exec (π.pc code 773) (FpMasked (fun s => s.RIP = (π.pc code 773))) (addssXmmXmmEffect (π.pc code 773) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[64, 24, 63]
    (.letOp (n := 69) (.out (π.pc code 774) (cmpR32R32Effect (π.pc code 774) 3 12 1) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 1] []) (.flag .ZF)) #v[12, 61]
    (.letOp (n := 70) (.out (π.pc code 774) (cmpR32R32Effect (π.pc code 774) 3 12 1) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 1] []) (.flag .SF)) #v[12, 61]
    (.letOp (n := 71) (.out (π.pc code 774) (cmpR32R32Effect (π.pc code 774) 3 12 1) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 1] []) (.flag .OF)) #v[12, 61]
    (.letOp (n := 72) (.exec (π.pc code 774) (fun s => s.RIP = (π.pc code 774)) (cmpR32R32Effect (π.pc code 774) 3 12 1) (Reg.operands [.gpr 12, .gpr 1] [])) #v[12, 61]
    (.letOp (n := 73) (.pure (condOp 14)) #v[69, 70, 71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 164, RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 117, RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 764) (movR32R32Effect (π.pc code 764) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 764) (fun s => s.RIP = (π.pc code 764)) (movR32R32Effect (π.pc code 764) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 765) (andR32Imm8Effect (π.pc code 765) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 765) (fun s => s.RIP = (π.pc code 765)) (andR32Imm8Effect (π.pc code 765) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 766) (testR8Imm8Effect (π.pc code 766) 12 0x3) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 766) (fun s => s.RIP = (π.pc code 766)) (testR8Imm8Effect (π.pc code 766) 12 0x3) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 173, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 116, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 750) (movupsXmmM128Effect (π.pc code 750) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 750) (ForAllInputs (DataLoadPre (π.pc code 750) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 750) + BitVec.ofNat 64 3)) 16)) (movupsXmmM128Effect (π.pc code 750) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 751) (addR64Imm8Effect (π.pc code 751) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 751) (fun s => s.RIP = (π.pc code 751)) (addR64Imm8Effect (π.pc code 751) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 752) (mulpsXmmXmmEffect (π.pc code 752) 3 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 752) (mulpsXmmXmmEffect (π.pc code 752) 3 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 752) (FpMasked (fun s => s.RIP = (π.pc code 752))) (mulpsXmmXmmEffect (π.pc code 752) 3 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 753) (addssXmmXmmEffect (π.pc code 753) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 60, 59]
    (.letOp (n := 63) (.out (π.pc code 753) (addssXmmXmmEffect (π.pc code 753) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 60, 59]
    (.letOp (n := 64) (.exec (π.pc code 753) (FpMasked (fun s => s.RIP = (π.pc code 753))) (addssXmmXmmEffect (π.pc code 753) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 60, 59]
    (.letOp (n := 65) (.out (π.pc code 754) (movapsXmmXmmEffect (π.pc code 754) 3 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 0] []) (.reg (.xmm 2))) #v[60]
    (.letOp (n := 66) (.exec (π.pc code 754) (fun s => s.RIP = (π.pc code 754)) (movapsXmmXmmEffect (π.pc code 754) 3 2 0) (Reg.operands [.xmm 0] [])) #v[60]
    (.letOp (n := 67) (.out (π.pc code 755) (shufpsXmmXmmImm8Effect (π.pc code 755) 4 2 0 0x55) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0] []) (.reg (.xmm 2))) #v[65, 60]
    (.letOp (n := 68) (.exec (π.pc code 755) (fun s => s.RIP = (π.pc code 755)) (shufpsXmmXmmImm8Effect (π.pc code 755) 4 2 0 0x55) (Reg.operands [.xmm 2, .xmm 0] [])) #v[65, 60]
    (.letOp (n := 69) (.out (π.pc code 756) (addssXmmXmmEffect (π.pc code 756) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[63, 67, 62]
    (.letOp (n := 70) (.out (π.pc code 756) (addssXmmXmmEffect (π.pc code 756) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[63, 67, 62]
    (.letOp (n := 71) (.exec (π.pc code 756) (FpMasked (fun s => s.RIP = (π.pc code 756))) (addssXmmXmmEffect (π.pc code 756) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[63, 67, 62]
    (.letOp (n := 72) (.out (π.pc code 757) (movapsXmmXmmEffect (π.pc code 757) 3 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 0] []) (.reg (.xmm 2))) #v[60]
    (.letOp (n := 73) (.exec (π.pc code 757) (fun s => s.RIP = (π.pc code 757)) (movapsXmmXmmEffect (π.pc code 757) 3 2 0) (Reg.operands [.xmm 0] [])) #v[60]
    (.letOp (n := 74) (.out (π.pc code 758) (unpckhpsXmmXmmEffect (π.pc code 758) 3 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0] []) (.reg (.xmm 2))) #v[72, 60]
    (.letOp (n := 75) (.exec (π.pc code 758) (fun s => s.RIP = (π.pc code 758)) (unpckhpsXmmXmmEffect (π.pc code 758) 3 2 0) (Reg.operands [.xmm 2, .xmm 0] [])) #v[72, 60]
    (.letOp (n := 76) (.out (π.pc code 759) (shufpsXmmXmmImm8Effect (π.pc code 759) 4 0 0 0xff) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[60, 60]
    (.letOp (n := 77) (.exec (π.pc code 759) (fun s => s.RIP = (π.pc code 759)) (shufpsXmmXmmImm8Effect (π.pc code 759) 4 0 0 0xff) (Reg.operands [.xmm 0, .xmm 0] [])) #v[60, 60]
    (.letOp (n := 78) (.out (π.pc code 760) (addssXmmXmmEffect (π.pc code 760) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[70, 74, 69]
    (.letOp (n := 79) (.out (π.pc code 760) (addssXmmXmmEffect (π.pc code 760) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[70, 74, 69]
    (.letOp (n := 80) (.exec (π.pc code 760) (FpMasked (fun s => s.RIP = (π.pc code 760))) (addssXmmXmmEffect (π.pc code 760) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[70, 74, 69]
    (.letOp (n := 81) (.out (π.pc code 761) (addssXmmXmmEffect (π.pc code 761) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[79, 76, 78]
    (.letOp (n := 82) (.out (π.pc code 761) (addssXmmXmmEffect (π.pc code 761) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[79, 76, 78]
    (.letOp (n := 83) (.exec (π.pc code 761) (FpMasked (fun s => s.RIP = (π.pc code 761))) (addssXmmXmmEffect (π.pc code 761) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[79, 76, 78]
    (.letOp (n := 84) (.out (π.pc code 762) (cmpR64R64Effect (π.pc code 762) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[57, 2]
    (.letOp (n := 85) (.exec (π.pc code 762) (fun s => s.RIP = (π.pc code 762)) (cmpR64R64Effect (π.pc code 762) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 86) (.pure (condOp 5)) #v[84]
    (.terminate (.condBr (Fin.last 86) ⟨.local 114, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩ ⟨.local 115, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩)))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 743) (movR32R32Effect (π.pc code 743) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 743) (fun s => s.RIP = (π.pc code 743)) (movR32R32Effect (π.pc code 743) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 744) (movR64R64Effect (π.pc code 744) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 744) (fun s => s.RIP = (π.pc code 744)) (movR64R64Effect (π.pc code 744) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 745) (pxorXmmXmmEffect (π.pc code 745) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 745) (fun s => s.RIP = (π.pc code 745)) (pxorXmmXmmEffect (π.pc code 745) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 746) (shrR32Effect (π.pc code 746) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 746) (fun s => s.RIP = (π.pc code 746)) (shrR32Effect (π.pc code 746) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 747) (shlR64Effect (π.pc code 747) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 747) (fun s => s.RIP = (π.pc code 747)) (shlR64Effect (π.pc code 747) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 748) (addR64R64Effect (π.pc code 748) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 14] []) (.reg (.gpr 2))) #v[63, 14]
    (.letOp (n := 66) (.exec (π.pc code 748) (fun s => s.RIP = (π.pc code 748)) (addR64R64Effect (π.pc code 748) 2 14) (Reg.operands [.gpr 2, .gpr 14] [])) #v[63, 14]
    (.letOp (n := 67) (.exec (π.pc code 749) (fun s => s.RIP = (π.pc code 749)) (fun _ => nopEffect (π.pc code 749) 11) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 114, RegMap.args [(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 738) (movR64M64Effect (π.pc code 738) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 738) (ForAllInputs (DataLoadPre (π.pc code 738) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 738) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 738) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 739) (cmpMImm8Effect (π.pc code 739) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 739) (cmpMImm8Effect (π.pc code 739) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 739) (ForAllInputs (DataLoadPre (π.pc code 739) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 739) + BitVec.ofNat 64 8)) 4)) (cmpMImm8Effect (π.pc code 739) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 740) (movR64M64Effect (π.pc code 740) 5 (.base 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 740) (ForAllInputs (DataLoadPre (π.pc code 740) (fun s => AddrMode.addr (.base 0 (.d8 0x38)) s ((π.pc code 740) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 740) 5 (.base 0 (.d8 0x38))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 741) (movR64M64Effect (π.pc code 741) 3 (.base 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 741) (ForAllInputs (DataLoadPre (π.pc code 741) (fun s => AddrMode.addr (.base 0 (.d32 0x90)) s ((π.pc code 741) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 741) 3 (.base 0 (.d32 0x90))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 64) ⟨.local 212, RegMap.args [(0, 55), (1, 1), (3, 62), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 113, RegMap.args [(0, 55), (1, 1), (3, 62), (4, 4), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 733) (cdqeEffect (π.pc code 733) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 733) (fun s => s.RIP = (π.pc code 733)) (cdqeEffect (π.pc code 733) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 734) (leaR64Effect (π.pc code 734) 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 0] []) (.reg (.gpr 2))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 734) (fun s => s.RIP = (π.pc code 734)) (leaR64Effect (π.pc code 734) 2 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 735) (movssXmmM32Effect (π.pc code 735) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 735) (ForAllInputs (DataLoadPre (π.pc code 735) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 735) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 735) 4 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 736) (addssXmmM32Effect (π.pc code 736) 5 0 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[59, 39, 3, 55]
    (.letOp (n := 62) (.out (π.pc code 736) (addssXmmM32Effect (π.pc code 736) 5 0 (.sib 3 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 0))) #v[59, 39, 3, 55]
    (.letOp (n := 63) (.exec (π.pc code 736) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 736) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 736) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 736) 5 0 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 3, .gpr 0] [])) #v[59, 39, 3, 55]
    (.letOp (n := 64) (.exec (π.pc code 737) (ForAllInputs (DataStorePre (π.pc code 737) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 737) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 737) 4 0 (.base 2 .none)) (Reg.operands [.xmm 0, .gpr 2] [])) #v[62, 57]
    (.terminate (.br ⟨.local 112, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 731) (andR32Imm8Effect (π.pc code 731) 3 2 0xfe) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 731) (fun s => s.RIP = (π.pc code 731)) (andR32Imm8Effect (π.pc code 731) 3 2 0xfe) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 732) (addR32R32Effect (π.pc code 732) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 732) (fun s => s.RIP = (π.pc code 732)) (addR32R32Effect (π.pc code 732) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 55]
    (.terminate (.br ⟨.local 111, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 725) (movqXmmM64Effect (π.pc code 725) 6 1 (.sib 14 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 1] []) (.reg (.xmm 1))) #v[14, 1]
    (.letOp (n := 56) (.exec (π.pc code 725) (ForAllInputs (DataLoadPre (π.pc code 725) (fun s => AddrMode.addr (.sib 14 (some 1) 2 .none) s ((π.pc code 725) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 725) 6 1 (.sib 14 (some 1) 2 .none)) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 57) (.out (π.pc code 726) (movqXmmM64Effect (π.pc code 726) 5 0 (.sib 3 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 3, .gpr 1] []) (.reg (.xmm 0))) #v[3, 1]
    (.letOp (n := 58) (.exec (π.pc code 726) (ForAllInputs (DataLoadPre (π.pc code 726) (fun s => AddrMode.addr (.sib 3 (some 1) 2 .none) s ((π.pc code 726) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 726) 5 0 (.sib 3 (some 1) 2 .none)) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 1]
    (.letOp (n := 59) (.out (π.pc code 727) (addpsXmmXmmEffect (π.pc code 727) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 727) (addpsXmmXmmEffect (π.pc code 727) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[57, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 727) (FpMasked (fun s => s.RIP = (π.pc code 727))) (addpsXmmXmmEffect (π.pc code 727) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 62) (.exec (π.pc code 728) (ForAllInputs (DataStorePre (π.pc code 728) (fun s => AddrMode.addr (.sib 14 (some 1) 2 .none) s ((π.pc code 728) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 728) 5 0 (.sib 14 (some 1) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 1] [])) #v[60, 14, 1]
    (.letOp (n := 63) (.out (π.pc code 729) (testR8Imm8LowEffect (π.pc code 729) 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 729) (fun s => s.RIP = (π.pc code 729)) (testR8Imm8LowEffect (π.pc code 729) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 112, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 110, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 60), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 721) (movR32R32Effect (π.pc code 721) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 721) (fun s => s.RIP = (π.pc code 721)) (movR32R32Effect (π.pc code 721) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 722) (subR32R32Effect (π.pc code 722) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 722) (fun s => s.RIP = (π.pc code 722)) (subR32R32Effect (π.pc code 722) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 723) (cmpR32Imm8Effect (π.pc code 723) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 723) (fun s => s.RIP = (π.pc code 723)) (cmpR32Imm8Effect (π.pc code 723) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 111, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 109, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 716) (movR32R32Effect (π.pc code 716) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 716) (fun s => s.RIP = (π.pc code 716)) (movR32R32Effect (π.pc code 716) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 717) (andR32Imm8Effect (π.pc code 717) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 717) (fun s => s.RIP = (π.pc code 717)) (andR32Imm8Effect (π.pc code 717) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 718) (movR32R32Effect (π.pc code 718) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 718) (fun s => s.RIP = (π.pc code 718)) (movR32R32Effect (π.pc code 718) 2 1 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 719) (cmpR32R32Effect (π.pc code 719) 3 0 12) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[57, 12]
    (.letOp (n := 62) (.exec (π.pc code 719) (fun s => s.RIP = (π.pc code 719)) (cmpR32R32Effect (π.pc code 719) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 179, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 108, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 709) (movupsXmmM128Effect (π.pc code 709) 5 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 709) (ForAllInputs (DataLoadPre (π.pc code 709) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 709) + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect (π.pc code 709) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 710) (movupsXmmM128Effect (π.pc code 710) 4 4 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 3, .gpr 0] []) (.reg (.xmm 4))) #v[3, 0]
    (.letOp (n := 58) (.exec (π.pc code 710) (ForAllInputs (DataLoadPre (π.pc code 710) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 710) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 710) 4 4 (.sib 3 (some 0) 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 59) (.out (π.pc code 711) (addpsXmmXmmEffect (π.pc code 711) 3 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[55, 57, 39]
    (.letOp (n := 60) (.out (π.pc code 711) (addpsXmmXmmEffect (π.pc code 711) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[55, 57, 39]
    (.letOp (n := 61) (.exec (π.pc code 711) (FpMasked (fun s => s.RIP = (π.pc code 711))) (addpsXmmXmmEffect (π.pc code 711) 3 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[55, 57, 39]
    (.letOp (n := 62) (.exec (π.pc code 712) (ForAllInputs (DataStorePre (π.pc code 712) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 712) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 712) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 0] [])) #v[60, 14, 0]
    (.letOp (n := 63) (.out (π.pc code 713) (addR64Imm8Effect (π.pc code 713) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 713) (fun s => s.RIP = (π.pc code 713)) (addR64Imm8Effect (π.pc code 713) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.out (π.pc code 714) (cmpR64R64Effect (π.pc code 714) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[63, 2]
    (.letOp (n := 66) (.exec (π.pc code 714) (fun s => s.RIP = (π.pc code 714)) (cmpR64R64Effect (π.pc code 714) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[63, 2]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 106, RegMap.args [(0, 63), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 107, RegMap.args [(0, 63), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 706) (shrR32Effect (π.pc code 706) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 706) (fun s => s.RIP = (π.pc code 706)) (shrR32Effect (π.pc code 706) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 707) (xorR32R32Effect (π.pc code 707) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 707) (fun s => s.RIP = (π.pc code 707)) (xorR32R32Effect (π.pc code 707) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 708) (shlR64Effect (π.pc code 708) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 708) (fun s => s.RIP = (π.pc code 708)) (shlR64Effect (π.pc code 708) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 57), (2, 59), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 703) (cmpMImm8Effect (π.pc code 703) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 703) (cmpMImm8Effect (π.pc code 703) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 703) (ForAllInputs (DataLoadPre (π.pc code 703) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 703) + BitVec.ofNat 64 8)) 4)) (cmpMImm8Effect (π.pc code 703) 8 32 (.sib 4 none 0 (.d32 0xc0)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 704) (movR32R32Effect (π.pc code 704) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 704) (fun s => s.RIP = (π.pc code 704)) (movR32R32Effect (π.pc code 704) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 60) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 60) ⟨.local 213, RegMap.args [(2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 105, RegMap.args [(2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 698) (leaR64Effect (π.pc code 698) 2 (.base 3 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 698) (fun s => s.RIP = (π.pc code 698)) (leaR64Effect (π.pc code 698) 2 (.base 3 (.d8 0x4))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 699) (movR64R64Effect (π.pc code 699) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 699) (fun s => s.RIP = (π.pc code 699)) (movR64R64Effect (π.pc code 699) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 700) (subR64R64Effect (π.pc code 700) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 700) (fun s => s.RIP = (π.pc code 700)) (subR64R64Effect (π.pc code 700) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 701) (cmpR64Imm8Effect (π.pc code 701) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 701) (cmpR64Imm8Effect (π.pc code 701) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 701) (fun s => s.RIP = (π.pc code 701)) (cmpR64Imm8Effect (π.pc code 701) 0 0x8) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 180, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 104, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 696) (cmpR32Imm8Effect (π.pc code 696) 4 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 696) (fun s => s.RIP = (π.pc code 696)) (cmpR32Imm8Effect (π.pc code 696) 4 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 180, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 103, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 693) (testR32R32Effect (π.pc code 693) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.out (π.pc code 693) (testR32R32Effect (π.pc code 693) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 693) (testR32R32Effect (π.pc code 693) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 693) (fun s => s.RIP = (π.pc code 693)) (testR32R32Effect (π.pc code 693) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.out (π.pc code 694) (movR32M32Effect (π.pc code 694) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 694) (ForAllInputs (DataLoadPre (π.pc code 694) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 694) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 694) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 187, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 102, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 684) (movR64R64Effect (π.pc code 684) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 684) (fun s => s.RIP = (π.pc code 684)) (movR64R64Effect (π.pc code 684) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 685) (movR32R32Effect (π.pc code 685) 3 8 12) (EffectPart.reads (.reg (.gpr 8)) [.gpr 12] []) (.reg (.gpr 8))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 685) (fun s => s.RIP = (π.pc code 685)) (movR32R32Effect (π.pc code 685) 3 8 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 686) (movR32R32Effect (π.pc code 686) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 686) (fun s => s.RIP = (π.pc code 686)) (movR32R32Effect (π.pc code 686) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 687) (movR64M64Effect (π.pc code 687) 3 (.base 3 (.d32 0x98))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 687) (ForAllInputs (DataLoadPre (π.pc code 687) (fun s => AddrMode.addr (.base 3 (.d32 0x98)) s ((π.pc code 687) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 687) 3 (.base 3 (.d32 0x98))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 688) (movR64M64Effect (π.pc code 688) 2 (.sib 4 none 0 (.d32 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 688) (ForAllInputs (DataLoadPre (π.pc code 688) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd0)) s ((π.pc code 688) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 688) 2 (.sib 4 none 0 (.d32 0xd0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 689) (movR64R64Effect (π.pc code 689) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 66) (.exec (π.pc code 689) (fun s => s.RIP = (π.pc code 689)) (movR64R64Effect (π.pc code 689) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 67) (.out (π.pc code 690) (addR64M64Effect (π.pc code 690) 2 (.base 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[63, 55]
    (.letOp (n := 68) (.exec (π.pc code 690) (ForAllInputs (DataLoadPre (π.pc code 690) (fun s => AddrMode.addr (.base 0 (.d8 0x58)) s ((π.pc code 690) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 690) 2 (.base 0 (.d8 0x58))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[63, 55]
    (.letOp (n := 69) (.out (π.pc code 691) (movR64R64Effect (π.pc code 691) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 70) (.exec (π.pc code 691) (fun s => s.RIP = (π.pc code 691)) (movR64R64Effect (π.pc code 691) 7 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 71) (.out (π.pc code 692) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 693)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 692) (ForAllInputs (DataPushPre (π.pc code 692))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 693)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 693⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 55), (1, 59), (2, 67), (3, 61), (4, 71), (5, 5), (6, 65), (7, 69), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 101, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 678) (movR64M64Effect (π.pc code 678) 15 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 678) (ForAllInputs (DataLoadPre (π.pc code 678) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 678) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 678) 15 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 679) (movR64M64Effect (π.pc code 679) 6 (.base 3 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 679) (ForAllInputs (DataLoadPre (π.pc code 679) (fun s => AddrMode.addr (.base 3 (.d32 0x90)) s ((π.pc code 679) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 679) 6 (.base 3 (.d32 0x90))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 680) (movR32R32Effect (π.pc code 680) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 680) (fun s => s.RIP = (π.pc code 680)) (movR32R32Effect (π.pc code 680) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 681) (ForAllInputs (DataStorePre (π.pc code 681) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 681) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 681) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 62) (.out (π.pc code 682) (movR64R64Effect (π.pc code 682) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 682) (fun s => s.RIP = (π.pc code 682)) (movR64R64Effect (π.pc code 682) 7 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 683) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 684)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 683) (ForAllInputs (DataPushPre (π.pc code 683))) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 684)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 684⟩) #v[]
    (.terminate (.call ⟨.fn "quantize", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 64), (5, 5), (6, 57), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 100, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 674) (movR64M64Effect (π.pc code 674) 14 (.sib 4 none 0 (.d32 0x108))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 674) (ForAllInputs (DataLoadPre (π.pc code 674) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 674) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 674) 14 (.sib 4 none 0 (.d32 0x108))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 675) (movR32M32Effect (π.pc code 675) 12 (.sib 4 none 0 (.d32 0x114))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 675) (ForAllInputs (DataLoadPre (π.pc code 675) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x114)) s ((π.pc code 675) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 675) 12 (.sib 4 none 0 (.d32 0x114))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 676) (movR32R32Effect (π.pc code 676) 3 9 3) (EffectPart.reads (.reg (.gpr 9)) [.gpr 3] []) (.reg (.gpr 9))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 676) (fun s => s.RIP = (π.pc code 676)) (movR32R32Effect (π.pc code 676) 3 9 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 677) (movR64R64Effect (π.pc code 677) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 677) (fun s => s.RIP = (π.pc code 677)) (movR64R64Effect (π.pc code 677) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 99, RegMap.args [(0, 0), (1, 1), (3, 61), (4, 4), (5, 5), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 57), (13, 13), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 667) (movR64M64Effect (π.pc code 667) 7 (.sib 4 none 0 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 667) (ForAllInputs (DataLoadPre (π.pc code 667) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 667) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 667) 7 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 668) (ForAllInputs (DataRmwPre (π.pc code 668) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 668) + BitVec.ofNat 64 5)) 4)) (addMImm8Effect (π.pc code 668) 5 32 (.sib 4 none 0 (.d8 0x48)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 669) (movR32M32LowEffect (π.pc code 669) 0 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 669) (ForAllInputs (DataLoadPre (π.pc code 669) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 669) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 669) 0 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 670) (addR64R64Effect (π.pc code 670) 14 7) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 7] []) (.reg (.gpr 14))) #v[14, 55]
    (.letOp (n := 61) (.exec (π.pc code 670) (fun s => s.RIP = (π.pc code 670)) (addR64R64Effect (π.pc code 670) 14 7) (Reg.operands [.gpr 14, .gpr 7] [])) #v[14, 55]
    (.letOp (n := 62) (.out (π.pc code 671) (movR64M64Effect (π.pc code 671) 7 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 671) (ForAllInputs (DataLoadPre (π.pc code 671) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 671) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 671) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 672) (cmpMREffect (π.pc code 672) 3 32 0 (.base 7 (.d8 0xc))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[58, 62]
    (.letOp (n := 65) (.out (π.pc code 672) (cmpMREffect (π.pc code 672) 3 32 0 (.base 7 (.d8 0xc))) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 7] []) (.flag .SF)) #v[58, 62]
    (.letOp (n := 66) (.out (π.pc code 672) (cmpMREffect (π.pc code 672) 3 32 0 (.base 7 (.d8 0xc))) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 7] []) (.flag .OF)) #v[58, 62]
    (.letOp (n := 67) (.exec (π.pc code 672) (ForAllInputs (DataLoadPre (π.pc code 672) (fun s => AddrMode.addr (.base 7 (.d8 0xc)) s ((π.pc code 672) + BitVec.ofNat 64 3)) 4)) (cmpMREffect (π.pc code 672) 3 32 0 (.base 7 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[58, 62]
    (.letOp (n := 68) (.pure (condOp 15)) #v[64, 65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 46, RegMap.args [(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 98, RegMap.args [(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 666) (fun s => s.RIP = (π.pc code 666)) (fun _ => nopEffect (π.pc code 666) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 97, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 659) (movR64M64Effect (π.pc code 659) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 659) (ForAllInputs (DataLoadPre (π.pc code 659) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 659) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 659) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 660) (addR64Imm8Effect (π.pc code 660) 5 0x4) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 660) (fun s => s.RIP = (π.pc code 660)) (addR64Imm8Effect (π.pc code 660) 5 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 661) (addR64R64Effect (π.pc code 661) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 7] []) (.reg (.gpr 12))) #v[12, 55]
    (.letOp (n := 60) (.exec (π.pc code 661) (fun s => s.RIP = (π.pc code 661)) (addR64R64Effect (π.pc code 661) 12 7) (Reg.operands [.gpr 12, .gpr 7] [])) #v[12, 55]
    (.letOp (n := 61) (.out (π.pc code 662) (movR64M64Effect (π.pc code 662) 7 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 662) (ForAllInputs (DataLoadPre (π.pc code 662) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 662) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 662) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 663) (addR64R64Effect (π.pc code 663) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 61]
    (.letOp (n := 64) (.exec (π.pc code 663) (fun s => s.RIP = (π.pc code 663)) (addR64R64Effect (π.pc code 663) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 61]
    (.letOp (n := 65) (.out (π.pc code 664) (cmpR64R64Effect (π.pc code 664) 13 5) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 5] []) (.flag .ZF)) #v[13, 57]
    (.letOp (n := 66) (.exec (π.pc code 664) (fun s => s.RIP = (π.pc code 664)) (cmpR64R64Effect (π.pc code 664) 13 5) (Reg.operands [.gpr 13, .gpr 5] [])) #v[13, 57]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 81, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 96, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 652) (movssXmmM32Effect (π.pc code 652) 5 0 (.sib 0 (some 6) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0, .gpr 6] []) (.reg (.xmm 0))) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 652) (ForAllInputs (DataLoadPre (π.pc code 652) (fun s => AddrMode.addr (.sib 0 (some 6) 0 .none) s ((π.pc code 652) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 652) 5 0 (.sib 0 (some 6) 0 .none)) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.out (π.pc code 653) (mulssXmmXmmEffect (π.pc code 653) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 653) (mulssXmmXmmEffect (π.pc code 653) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[55, 25, 39]
    (.letOp (n := 59) (.exec (π.pc code 653) (FpMasked (fun s => s.RIP = (π.pc code 653))) (mulssXmmXmmEffect (π.pc code 653) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 60) (.out (π.pc code 654) (addssXmmM32Effect (π.pc code 654) 5 0 (.sib 1 (some 6) 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 1, .gpr 6] []) (.reg (.mxcsr))) #v[58, 57, 1, 6]
    (.letOp (n := 61) (.out (π.pc code 654) (addssXmmM32Effect (π.pc code 654) 5 0 (.sib 1 (some 6) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 1, .gpr 6] []) (.reg (.xmm 0))) #v[58, 57, 1, 6]
    (.letOp (n := 62) (.exec (π.pc code 654) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 654) (fun s => AddrMode.addr (.sib 1 (some 6) 0 .none) s ((π.pc code 654) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 654) 5 0 (.sib 1 (some 6) 0 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 1, .gpr 6] [])) #v[58, 57, 1, 6]
    (.letOp (n := 63) (.exec (π.pc code 655) (ForAllInputs (DataStorePre (π.pc code 655) (fun s => AddrMode.addr (.sib 1 (some 6) 0 .none) s ((π.pc code 655) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 655) 5 0 (.sib 1 (some 6) 0 .none)) (Reg.operands [.xmm 0, .gpr 1, .gpr 6] [])) #v[61, 1, 6]
    (.letOp (n := 64) (.out (π.pc code 656) (addR64Imm8Effect (π.pc code 656) 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 65) (.exec (π.pc code 656) (fun s => s.RIP = (π.pc code 656)) (addR64Imm8Effect (π.pc code 656) 6 0x4) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 66) (.out (π.pc code 657) (cmpR64R64Effect (π.pc code 657) 9 6) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 6] []) (.flag .ZF)) #v[9, 64]
    (.letOp (n := 67) (.exec (π.pc code 657) (fun s => s.RIP = (π.pc code 657)) (cmpR64R64Effect (π.pc code 657) 9 6) (Reg.operands [.gpr 9, .gpr 6] [])) #v[9, 64]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 95, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 64), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 66), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 650) (xorR32R32Effect (π.pc code 650) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 650) (fun s => s.RIP = (π.pc code 650)) (xorR32R32Effect (π.pc code 650) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 651) (fun s => s.RIP = (π.pc code 651)) (fun _ => nopEffect (π.pc code 651) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 644) (leaR64Effect (π.pc code 644) 7 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 644) (fun s => s.RIP = (π.pc code 644)) (leaR64Effect (π.pc code 644) 7 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 645) (movR64R64Effect (π.pc code 645) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 645) (fun s => s.RIP = (π.pc code 645)) (movR64R64Effect (π.pc code 645) 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 646) (movssXmmM32Effect (π.pc code 646) 5 2 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 5] []) (.reg (.xmm 2))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 646) (ForAllInputs (DataLoadPre (π.pc code 646) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 646) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 646) 5 2 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 647) (subR64R64Effect (π.pc code 647) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 62) (.exec (π.pc code 647) (fun s => s.RIP = (π.pc code 647)) (subR64R64Effect (π.pc code 647) 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 63) (.out (π.pc code 648) (cmpR64Imm8Effect (π.pc code 648) 6 0x8) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 648) (cmpR64Imm8Effect (π.pc code 648) 6 0x8) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 648) (fun s => s.RIP = (π.pc code 648)) (cmpR64Imm8Effect (π.pc code 648) 6 0x8) (Reg.operands [.gpr 6] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 83, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 63), (19, 64), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 63), (19, 64), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 637) (movR64M64Effect (π.pc code 637) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 637) (ForAllInputs (DataLoadPre (π.pc code 637) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 637) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 637) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 638) (addR64Imm8Effect (π.pc code 638) 5 0x4) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 638) (fun s => s.RIP = (π.pc code 638)) (addR64Imm8Effect (π.pc code 638) 5 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 639) (addR64R64Effect (π.pc code 639) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 7] []) (.reg (.gpr 12))) #v[12, 55]
    (.letOp (n := 60) (.exec (π.pc code 639) (fun s => s.RIP = (π.pc code 639)) (addR64R64Effect (π.pc code 639) 12 7) (Reg.operands [.gpr 12, .gpr 7] [])) #v[12, 55]
    (.letOp (n := 61) (.out (π.pc code 640) (movR64M64Effect (π.pc code 640) 7 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 640) (ForAllInputs (DataLoadPre (π.pc code 640) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 640) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 640) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 641) (addR64R64Effect (π.pc code 641) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 61]
    (.letOp (n := 64) (.exec (π.pc code 641) (fun s => s.RIP = (π.pc code 641)) (addR64R64Effect (π.pc code 641) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 61]
    (.letOp (n := 65) (.out (π.pc code 642) (cmpR64R64Effect (π.pc code 642) 13 5) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 5] []) (.flag .ZF)) #v[13, 57]
    (.letOp (n := 66) (.exec (π.pc code 642) (fun s => s.RIP = (π.pc code 642)) (cmpR64R64Effect (π.pc code 642) 13 5) (Reg.operands [.gpr 13, .gpr 5] [])) #v[13, 57]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 97, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 92, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 631) (movsxdR64R32Effect (π.pc code 631) 3 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 631) (fun s => s.RIP = (π.pc code 631)) (movsxdR64R32Effect (π.pc code 631) 3 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 632) (leaR64Effect (π.pc code 632) 7 (.sib 1 (some 6) 2 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1, .gpr 6] []) (.reg (.gpr 7))) #v[1, 55]
    (.letOp (n := 58) (.exec (π.pc code 632) (fun s => s.RIP = (π.pc code 632)) (leaR64Effect (π.pc code 632) 7 (.sib 1 (some 6) 2 .none)) (Reg.operands [.gpr 1, .gpr 6] [])) #v[1, 55]
    (.letOp (n := 59) (.out (π.pc code 633) (addR64R64Effect (π.pc code 633) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 12] []) (.reg (.gpr 6))) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 633) (fun s => s.RIP = (π.pc code 633)) (addR64R64Effect (π.pc code 633) 6 12) (Reg.operands [.gpr 6, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 61) (.out (π.pc code 634) (mulssXmmM32Effect (π.pc code 634) 6 2 (.sib 11 (some 6) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 11, .gpr 6] []) (.reg (.mxcsr))) #v[25, 39, 11, 59]
    (.letOp (n := 62) (.out (π.pc code 634) (mulssXmmM32Effect (π.pc code 634) 6 2 (.sib 11 (some 6) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 11, .gpr 6] []) (.reg (.xmm 2))) #v[25, 39, 11, 59]
    (.letOp (n := 63) (.exec (π.pc code 634) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 634) (fun s => AddrMode.addr (.sib 11 (some 6) 2 .none) s ((π.pc code 634) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 634) 6 2 (.sib 11 (some 6) 2 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 11, .gpr 6] [])) #v[25, 39, 11, 59]
    (.letOp (n := 64) (.out (π.pc code 635) (addssXmmM32Effect (π.pc code 635) 4 2 (.base 7 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 7] []) (.reg (.mxcsr))) #v[62, 61, 57]
    (.letOp (n := 65) (.out (π.pc code 635) (addssXmmM32Effect (π.pc code 635) 4 2 (.base 7 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 7] []) (.reg (.xmm 2))) #v[62, 61, 57]
    (.letOp (n := 66) (.exec (π.pc code 635) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 635) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 635) + BitVec.ofNat 64 4)) 4))) (addssXmmM32Effect (π.pc code 635) 4 2 (.base 7 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 7] [])) #v[62, 61, 57]
    (.letOp (n := 67) (.exec (π.pc code 636) (ForAllInputs (DataStorePre (π.pc code 636) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 636) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 636) 4 2 (.base 7 .none)) (Reg.operands [.xmm 2, .gpr 7] [])) #v[65, 57]
    (.terminate (.br ⟨.local 91, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 65), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 629) (andR32Imm8Effect (π.pc code 629) 4 10 0xfe) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 629) (fun s => s.RIP = (π.pc code 629)) (andR32Imm8Effect (π.pc code 629) 4 10 0xfe) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 630) (addR32R32Effect (π.pc code 630) 3 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 10] []) (.reg (.gpr 6))) #v[6, 55]
    (.letOp (n := 58) (.exec (π.pc code 630) (fun s => s.RIP = (π.pc code 630)) (addR32R32Effect (π.pc code 630) 3 6 10) (Reg.operands [.gpr 6, .gpr 10] [])) #v[6, 55]
    (.terminate (.br ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 616) (leaR64Effect (π.pc code 616) 15 (.sib 7 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7, .gpr 14] []) (.reg (.gpr 15))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 616) (fun s => s.RIP = (π.pc code 616)) (leaR64Effect (π.pc code 616) 15 (.sib 7 (some 14) 0 .none)) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.out (π.pc code 617) (addR64R64Effect (π.pc code 617) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 12] []) (.reg (.gpr 7))) #v[7, 12]
    (.letOp (n := 58) (.exec (π.pc code 617) (fun s => s.RIP = (π.pc code 617)) (addR64R64Effect (π.pc code 617) 7 12) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.letOp (n := 59) (.out (π.pc code 618) (movapsXmmXmmEffect (π.pc code 618) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 60) (.exec (π.pc code 618) (fun s => s.RIP = (π.pc code 618)) (movapsXmmXmmEffect (π.pc code 618) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 61) (.out (π.pc code 619) (movqXmmM64Effect (π.pc code 619) 6 0 (.sib 11 (some 7) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 11, .gpr 7] []) (.reg (.xmm 0))) #v[11, 57]
    (.letOp (n := 62) (.exec (π.pc code 619) (ForAllInputs (DataLoadPre (π.pc code 619) (fun s => AddrMode.addr (.sib 11 (some 7) 2 .none) s ((π.pc code 619) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 619) 6 0 (.sib 11 (some 7) 2 .none)) (Reg.operands [.gpr 11, .gpr 7] [])) #v[11, 57]
    (.letOp (n := 63) (.out (π.pc code 620) (shufpsXmmXmmImm8Effect (π.pc code 620) 4 1 1 0xe0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[59, 59]
    (.letOp (n := 64) (.exec (π.pc code 620) (fun s => s.RIP = (π.pc code 620)) (shufpsXmmXmmImm8Effect (π.pc code 620) 4 1 1 0xe0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[59, 59]
    (.letOp (n := 65) (.out (π.pc code 621) (movqXmmXmmEffect (π.pc code 621) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 621) (fun s => s.RIP = (π.pc code 621)) (movqXmmXmmEffect (π.pc code 621) 4 1 1) (Reg.operands [.xmm 1] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 622) (mulpsXmmXmmEffect (π.pc code 622) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 65, 39]
    (.letOp (n := 68) (.out (π.pc code 622) (mulpsXmmXmmEffect (π.pc code 622) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[61, 65, 39]
    (.letOp (n := 69) (.exec (π.pc code 622) (FpMasked (fun s => s.RIP = (π.pc code 622))) (mulpsXmmXmmEffect (π.pc code 622) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[61, 65, 39]
    (.letOp (n := 70) (.out (π.pc code 623) (movqXmmM64Effect (π.pc code 623) 6 1 (.sib 8 (some 15) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 8, .gpr 15] []) (.reg (.xmm 1))) #v[8, 55]
    (.letOp (n := 71) (.exec (π.pc code 623) (ForAllInputs (DataLoadPre (π.pc code 623) (fun s => AddrMode.addr (.sib 8 (some 15) 2 .none) s ((π.pc code 623) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 623) 6 1 (.sib 8 (some 15) 2 .none)) (Reg.operands [.gpr 8, .gpr 15] [])) #v[8, 55]
    (.letOp (n := 72) (.out (π.pc code 624) (movqXmmXmmEffect (π.pc code 624) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[68]
    (.letOp (n := 73) (.exec (π.pc code 624) (fun s => s.RIP = (π.pc code 624)) (movqXmmXmmEffect (π.pc code 624) 4 0 0) (Reg.operands [.xmm 0] [])) #v[68]
    (.letOp (n := 74) (.out (π.pc code 625) (addpsXmmXmmEffect (π.pc code 625) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[72, 70, 67]
    (.letOp (n := 75) (.out (π.pc code 625) (addpsXmmXmmEffect (π.pc code 625) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[72, 70, 67]
    (.letOp (n := 76) (.exec (π.pc code 625) (FpMasked (fun s => s.RIP = (π.pc code 625))) (addpsXmmXmmEffect (π.pc code 625) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[72, 70, 67]
    (.letOp (n := 77) (.exec (π.pc code 626) (ForAllInputs (DataStorePre (π.pc code 626) (fun s => AddrMode.addr (.sib 8 (some 15) 2 .none) s ((π.pc code 626) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 626) 5 0 (.sib 8 (some 15) 2 .none)) (Reg.operands [.xmm 0, .gpr 8, .gpr 15] [])) #v[75, 8, 55]
    (.letOp (n := 78) (.out (π.pc code 627) (testR8Imm8Effect (π.pc code 627) 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 79) (.exec (π.pc code 627) (fun s => s.RIP = (π.pc code 627)) (testR8Imm8Effect (π.pc code 627) 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 80) (.pure (condOp 4)) #v[78]
    (.terminate (.condBr (Fin.last 80) ⟨.local 91, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 78), (22, 22), (23, 75), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩ ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 78), (22, 22), (23, 75), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 612) (movR32R32Effect (π.pc code 612) 3 10 3) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3] []) (.reg (.gpr 10))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 612) (fun s => s.RIP = (π.pc code 612)) (movR32R32Effect (π.pc code 612) 3 10 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 613) (subR32R32Effect (π.pc code 613) 3 10 6) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 6] []) (.reg (.gpr 10))) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 613) (fun s => s.RIP = (π.pc code 613)) (subR32R32Effect (π.pc code 613) 3 10 6) (Reg.operands [.gpr 10, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.out (π.pc code 614) (cmpR32Imm8Effect (π.pc code 614) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 614) (fun s => s.RIP = (π.pc code 614)) (cmpR32Imm8Effect (π.pc code 614) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 88, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 607) (movR32R32Effect (π.pc code 607) 2 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 607) (fun s => s.RIP = (π.pc code 607)) (movR32R32Effect (π.pc code 607) 2 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 608) (andR32Imm8Effect (π.pc code 608) 3 6 0xfc) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 608) (fun s => s.RIP = (π.pc code 608)) (andR32Imm8Effect (π.pc code 608) 3 6 0xfc) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 609) (movR32R32Effect (π.pc code 609) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 609) (fun s => s.RIP = (π.pc code 609)) (movR32R32Effect (π.pc code 609) 2 7 6) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 610) (cmpR32R32Effect (π.pc code 610) 2 6 3) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 3] []) (.flag .ZF)) #v[57, 3]
    (.letOp (n := 62) (.exec (π.pc code 610) (fun s => s.RIP = (π.pc code 610)) (cmpR32R32Effect (π.pc code 610) 2 6 3) (Reg.operands [.gpr 6, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 91, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 87, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 599) (movupsXmmM128Effect (π.pc code 599) 4 0 (.sib 0 (some 6) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0, .gpr 6] []) (.reg (.xmm 0))) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 599) (ForAllInputs (DataLoadPre (π.pc code 599) (fun s => AddrMode.addr (.sib 0 (some 6) 0 .none) s ((π.pc code 599) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 599) 4 0 (.sib 0 (some 6) 0 .none)) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.out (π.pc code 600) (movupsXmmM128Effect (π.pc code 600) 4 6 (.sib 1 (some 6) 0 .none)) (EffectPart.reads (.reg (.xmm 6)) [.gpr 1, .gpr 6] []) (.reg (.xmm 6))) #v[1, 6]
    (.letOp (n := 58) (.exec (π.pc code 600) (ForAllInputs (DataLoadPre (π.pc code 600) (fun s => AddrMode.addr (.sib 1 (some 6) 0 .none) s ((π.pc code 600) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 600) 4 6 (.sib 1 (some 6) 0 .none)) (Reg.operands [.gpr 1, .gpr 6] [])) #v[1, 6]
    (.letOp (n := 59) (.out (π.pc code 601) (mulpsXmmXmmEffect (π.pc code 601) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 601) (mulpsXmmXmmEffect (π.pc code 601) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 601) (FpMasked (fun s => s.RIP = (π.pc code 601))) (mulpsXmmXmmEffect (π.pc code 601) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 602) (addpsXmmXmmEffect (π.pc code 602) 3 0 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 602) (addpsXmmXmmEffect (π.pc code 602) 3 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.xmm 0))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 602) (FpMasked (fun s => s.RIP = (π.pc code 602))) (addpsXmmXmmEffect (π.pc code 602) 3 0 6) (Reg.operands [.xmm 0, .xmm 6, .mxcsr] [])) #v[60, 57, 59]
    (.letOp (n := 65) (.exec (π.pc code 603) (ForAllInputs (DataStorePre (π.pc code 603) (fun s => AddrMode.addr (.sib 1 (some 6) 0 .none) s ((π.pc code 603) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 603) 4 0 (.sib 1 (some 6) 0 .none)) (Reg.operands [.xmm 0, .gpr 1, .gpr 6] [])) #v[63, 1, 6]
    (.letOp (n := 66) (.out (π.pc code 604) (addR64Imm8Effect (π.pc code 604) 6 0x10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 67) (.exec (π.pc code 604) (fun s => s.RIP = (π.pc code 604)) (addR64Imm8Effect (π.pc code 604) 6 0x10) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 68) (.out (π.pc code 605) (cmpR64R64Effect (π.pc code 605) 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[66, 2]
    (.letOp (n := 69) (.exec (π.pc code 605) (fun s => s.RIP = (π.pc code 605)) (cmpR64R64Effect (π.pc code 605) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[66, 2]
    (.letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 85, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 86, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 57), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 593) (movapsXmmXmmEffect (π.pc code 593) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 56) (.exec (π.pc code 593) (fun s => s.RIP = (π.pc code 593)) (movapsXmmXmmEffect (π.pc code 593) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 57) (.out (π.pc code 594) (xorR32R32Effect (π.pc code 594) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 594) (fun s => s.RIP = (π.pc code 594)) (xorR32R32Effect (π.pc code 594) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 595) (shufpsXmmXmmImm8Effect (π.pc code 595) 4 1 1 0x0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 595) (fun s => s.RIP = (π.pc code 595)) (shufpsXmmXmmImm8Effect (π.pc code 595) 4 1 1 0x0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[55, 55]
    (.letOp (n := 61) (.exec (π.pc code 596) (fun s => s.RIP = (π.pc code 596)) (fun _ => nopEffect (π.pc code 596) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 597) (fun s => s.RIP = (π.pc code 597)) (fun _ => nopEffect (π.pc code 597) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 598) (fun s => s.RIP = (π.pc code 598)) (fun _ => nopEffect (π.pc code 598) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 85, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 591) (cmpMImm8Effect (π.pc code 591) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 591) (cmpMImm8Effect (π.pc code 591) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 591) (ForAllInputs (DataLoadPre (π.pc code 591) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 591) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 591) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 154, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 84, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 586) (leaR64Effect (π.pc code 586) 7 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 586) (fun s => s.RIP = (π.pc code 586)) (leaR64Effect (π.pc code 586) 7 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 587) (movR64R64Effect (π.pc code 587) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 587) (fun s => s.RIP = (π.pc code 587)) (movR64R64Effect (π.pc code 587) 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 588) (subR64R64Effect (π.pc code 588) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 588) (fun s => s.RIP = (π.pc code 588)) (subR64R64Effect (π.pc code 588) 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 589) (cmpR64Imm8Effect (π.pc code 589) 6 0x8) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 589) (cmpR64Imm8Effect (π.pc code 589) 6 0x8) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 589) (fun s => s.RIP = (π.pc code 589)) (cmpR64Imm8Effect (π.pc code 589) 6 0x8) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 83, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 583) (movssXmmM32Effect (π.pc code 583) 5 2 (.base 5 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 5] []) (.reg (.xmm 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 583) (ForAllInputs (DataLoadPre (π.pc code 583) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 583) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 583) 5 2 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 584) (cmpR32Imm8Effect (π.pc code 584) 3 3 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 584) (fun s => s.RIP = (π.pc code 584)) (cmpR32Imm8Effect (π.pc code 584) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 82, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 579) (movR32M32LowEffect (π.pc code 579) 2 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 579) (ForAllInputs (DataLoadPre (π.pc code 579) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 579) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 579) 2 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 580) (movR64M64Effect (π.pc code 580) 8 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 580) (ForAllInputs (DataLoadPre (π.pc code 580) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 580) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 580) 8 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 581) (leaR64Effect (π.pc code 581) 0 (.sib 11 (some 12) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11, .gpr 12] []) (.reg (.gpr 0))) #v[11, 12]
    (.letOp (n := 60) (.exec (π.pc code 581) (fun s => s.RIP = (π.pc code 581)) (leaR64Effect (π.pc code 581) 0 (.sib 11 (some 12) 2 .none)) (Reg.operands [.gpr 11, .gpr 12] [])) #v[11, 12]
    (.letOp (n := 61) (.out (π.pc code 582) (shlR64Effect (π.pc code 582) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 582) (fun s => s.RIP = (π.pc code 582)) (shlR64Effect (π.pc code 582) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 81, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 574) (testR32R32Effect (π.pc code 574) 2 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.out (π.pc code 574) (testR32R32Effect (π.pc code 574) 2 3 3) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 3] []) (.flag .SF)) #v[3, 3]
    (.letOp (n := 57) (.out (π.pc code 574) (testR32R32Effect (π.pc code 574) 2 3 3) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 3] []) (.flag .OF)) #v[3, 3]
    (.letOp (n := 58) (.exec (π.pc code 574) (fun s => s.RIP = (π.pc code 574)) (testR32R32Effect (π.pc code 574) 2 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 59) (.out (π.pc code 575) (movR64M64Effect (π.pc code 575) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 575) (ForAllInputs (DataLoadPre (π.pc code 575) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 575) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 575) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 576) (movR64M64Effect (π.pc code 576) 11 (.base 15 (.d32 0x100))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 15] []) (.reg (.gpr 11))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 576) (ForAllInputs (DataLoadPre (π.pc code 576) (fun s => AddrMode.addr (.base 15 (.d32 0x100)) s ((π.pc code 576) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 576) 11 (.base 15 (.d32 0x100))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 577) (movR64R64Effect (π.pc code 577) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 577) (fun s => s.RIP = (π.pc code 577)) (movR64R64Effect (π.pc code 577) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 65) ⟨.local 97, RegMap.args [(0, 0), (1, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 59), (10, 10), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 80, RegMap.args [(0, 0), (1, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 59), (10, 10), (11, 61), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 564) (movR64M64Effect (π.pc code 564) 15 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 564) (ForAllInputs (DataLoadPre (π.pc code 564) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 564) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 564) 15 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 565) (movR64M64Effect (π.pc code 565) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 565) (ForAllInputs (DataLoadPre (π.pc code 565) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 565) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 565) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 566) (movR64R64Effect (π.pc code 566) 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 60) (.exec (π.pc code 566) (fun s => s.RIP = (π.pc code 566)) (movR64R64Effect (π.pc code 566) 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 61) (.out (π.pc code 567) (xorR32R32Effect (π.pc code 567) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 567) (fun s => s.RIP = (π.pc code 567)) (xorR32R32Effect (π.pc code 567) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 568) (ForAllInputs (DataStorePre (π.pc code 568) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 568) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 568) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 64) (.out (π.pc code 569) (movR64M64Effect (π.pc code 569) 8 (.base 15 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 15] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 569) (ForAllInputs (DataLoadPre (π.pc code 569) (fun s => AddrMode.addr (.base 15 (.d32 0x90)) s ((π.pc code 569) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 569) 8 (.base 15 (.d32 0x90))) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 66) (.out (π.pc code 570) (addR64R64Effect (π.pc code 570) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8] []) (.reg (.gpr 1))) #v[57, 64]
    (.letOp (n := 67) (.exec (π.pc code 570) (fun s => s.RIP = (π.pc code 570)) (addR64R64Effect (π.pc code 570) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[57, 64]
    (.letOp (n := 68) (.exec (π.pc code 571) (ForAllInputs (DataStorePre (π.pc code 571) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 571) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 571) 8 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 69) (.out (π.pc code 572) (movR64R64Effect (π.pc code 572) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 572) (fun s => s.RIP = (π.pc code 572)) (movR64R64Effect (π.pc code 572) 7 1) (Reg.operands [.gpr 1] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 573) (callEffect (fun _ => (π.sym "memset")) (π.pc code 574)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 573) (ForAllInputs (DataPushPre (π.pc code 573))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 574)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 574⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 66), (2, 59), (3, 3), (4, 71), (5, 5), (6, 61), (7, 69), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 79, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 558) (movR64M64Effect (π.pc code 558) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 558) (ForAllInputs (DataLoadPre (π.pc code 558) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 558) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 558) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 559) (movsxdR64R32Effect (π.pc code 559) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 559) (fun s => s.RIP = (π.pc code 559)) (movsxdR64R32Effect (π.pc code 559) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 560) (leaR64Effect (π.pc code 560) 0 (.sib 0 (some 2) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 560) (fun s => s.RIP = (π.pc code 560)) (leaR64Effect (π.pc code 560) 0 (.sib 0 (some 2) 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 561) (movssXmmM32Effect (π.pc code 561) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 561) (ForAllInputs (DataLoadPre (π.pc code 561) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 561) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 561) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 562) (divssXmmXmmEffect (π.pc code 562) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[61, 25, 39]
    (.letOp (n := 64) (.out (π.pc code 562) (divssXmmXmmEffect (π.pc code 562) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[61, 25, 39]
    (.letOp (n := 65) (.exec (π.pc code 562) (FpMasked (fun s => s.RIP = (π.pc code 562))) (divssXmmXmmEffect (π.pc code 562) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[61, 25, 39]
    (.letOp (n := 66) (.exec (π.pc code 563) (ForAllInputs (DataStorePre (π.pc code 563) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 563) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 563) 4 0 (.base 0 .none)) (Reg.operands [.xmm 0, .gpr 0] [])) #v[64, 59]
    (.terminate (.br ⟨.local 78, RegMap.args [(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 556) (andR32Imm8Effect (π.pc code 556) 3 1 0xfe) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 556) (fun s => s.RIP = (π.pc code 556)) (andR32Imm8Effect (π.pc code 556) 3 1 0xfe) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 557) (addR32R32Effect (π.pc code 557) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[2, 55]
    (.letOp (n := 58) (.exec (π.pc code 557) (fun s => s.RIP = (π.pc code 557)) (addR32R32Effect (π.pc code 557) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 55]
    (.terminate (.br ⟨.local 77, RegMap.args [(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 545) (movR64M64Effect (π.pc code 545) 7 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 545) (ForAllInputs (DataLoadPre (π.pc code 545) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 545) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 545) 7 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 546) (movapsXmmXmmEffect (π.pc code 546) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 546) (fun s => s.RIP = (π.pc code 546)) (movapsXmmXmmEffect (π.pc code 546) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 547) (shufpsXmmXmmImm8Effect (π.pc code 547) 4 1 1 0xe0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 547) (fun s => s.RIP = (π.pc code 547)) (shufpsXmmXmmImm8Effect (π.pc code 547) 4 1 1 0xe0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[57, 57]
    (.letOp (n := 61) (.out (π.pc code 548) (movhpsXmmM64Effect (π.pc code 548) 7 1 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 548) (ForAllInputs (DataLoadPre (π.pc code 548) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 548) + BitVec.ofNat 64 7)) 8)) (movhpsXmmM64Effect (π.pc code 548) 7 1 (.rip (π.rel32 code 14))) (Reg.operands [.xmm 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 549) (addR64R64Effect (π.pc code 549) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 64) (.exec (π.pc code 549) (fun s => s.RIP = (π.pc code 549)) (addR64R64Effect (π.pc code 549) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 55]
    (.letOp (n := 65) (.out (π.pc code 550) (movR64M64Effect (π.pc code 550) 7 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 550) (ForAllInputs (DataLoadPre (π.pc code 550) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 550) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 550) 7 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 551) (movqXmmM64Effect (π.pc code 551) 5 0 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 7, .gpr 0] []) (.reg (.xmm 0))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 551) (ForAllInputs (DataLoadPre (π.pc code 551) (fun s => AddrMode.addr (.sib 7 (some 0) 2 .none) s ((π.pc code 551) + BitVec.ofNat 64 5)) 8)) (movqXmmM64Effect (π.pc code 551) 5 0 (.sib 7 (some 0) 2 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 552) (divpsXmmXmmEffect (π.pc code 552) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[67, 61, 39]
    (.letOp (n := 70) (.out (π.pc code 552) (divpsXmmXmmEffect (π.pc code 552) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[67, 61, 39]
    (.letOp (n := 71) (.exec (π.pc code 552) (FpMasked (fun s => s.RIP = (π.pc code 552))) (divpsXmmXmmEffect (π.pc code 552) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[67, 61, 39]
    (.letOp (n := 72) (.exec (π.pc code 553) (ForAllInputs (DataStorePre (π.pc code 553) (fun s => AddrMode.addr (.sib 7 (some 0) 2 .none) s ((π.pc code 553) + BitVec.ofNat 64 4)) 8)) (movlpsM64XmmEffect (π.pc code 553) 4 0 (.sib 7 (some 0) 2 .none)) (Reg.operands [.xmm 0, .gpr 7, .gpr 0] [])) #v[70, 65, 63]
    (.letOp (n := 73) (.out (π.pc code 554) (testR8Imm8LowEffect (π.pc code 554) 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 74) (.exec (π.pc code 554) (fun s => s.RIP = (π.pc code 554)) (testR8Imm8LowEffect (π.pc code 554) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 75) (.pure (condOp 4)) #v[73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 78, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 73), (22, 22), (23, 70), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 76, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 73), (22, 22), (23, 70), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 541) (movR32M32LowEffect (π.pc code 541) 1 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 541) (ForAllInputs (DataLoadPre (π.pc code 541) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 541) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 541) 1 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 542) (subR32R32Effect (π.pc code 542) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 542) (fun s => s.RIP = (π.pc code 542)) (subR32R32Effect (π.pc code 542) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 543) (cmpMREffect (π.pc code 543) 4 32 0 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[0, 4]
    (.letOp (n := 60) (.exec (π.pc code 543) (ForAllInputs (DataLoadPre (π.pc code 543) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 543) + BitVec.ofNat 64 4)) 4)) (cmpMREffect (π.pc code 543) 4 32 0 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 77, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 75, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 535) (movR32M32LowEffect (π.pc code 535) 7 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 535) (ForAllInputs (DataLoadPre (π.pc code 535) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 535) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 535) 7 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 536) (movR32R32Effect (π.pc code 536) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 536) (fun s => s.RIP = (π.pc code 536)) (movR32R32Effect (π.pc code 536) 2 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 537) (andR32Imm8Effect (π.pc code 537) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 537) (fun s => s.RIP = (π.pc code 537)) (andR32Imm8Effect (π.pc code 537) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 538) (andR32Imm8Effect (π.pc code 538) 3 7 0x3) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 538) (fun s => s.RIP = (π.pc code 538)) (andR32Imm8Effect (π.pc code 538) 3 7 0x3) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 539) (movR32R32Effect (π.pc code 539) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 539) (fun s => s.RIP = (π.pc code 539)) (movR32R32Effect (π.pc code 539) 2 2 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 65) ⟨.local 78, RegMap.args [(0, 59), (2, 63), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 74, RegMap.args [(0, 59), (2, 63), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 529) (movupsXmmM128Effect (π.pc code 529) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 529) (ForAllInputs (DataLoadPre (π.pc code 529) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 529) + BitVec.ofNat 64 3)) 16)) (movupsXmmM128Effect (π.pc code 529) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 530) (addR64Imm8Effect (π.pc code 530) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 530) (fun s => s.RIP = (π.pc code 530)) (addR64Imm8Effect (π.pc code 530) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 531) (divpsXmmXmmEffect (π.pc code 531) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 531) (divpsXmmXmmEffect (π.pc code 531) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 531) (FpMasked (fun s => s.RIP = (π.pc code 531))) (divpsXmmXmmEffect (π.pc code 531) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.exec (π.pc code 532) (ForAllInputs (DataStorePre (π.pc code 532) (fun s => AddrMode.addr (.base 0 (.d8 0xf0)) s ((π.pc code 532) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 532) 4 0 (.base 0 (.d8 0xf0))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[60, 57]
    (.letOp (n := 63) (.out (π.pc code 533) (cmpR64R64Effect (π.pc code 533) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[57, 2]
    (.letOp (n := 64) (.exec (π.pc code 533) (fun s => s.RIP = (π.pc code 533)) (cmpR64R64Effect (π.pc code 533) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 72, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 73, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 521) (movR64M64Effect (π.pc code 521) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 521) (ForAllInputs (DataLoadPre (π.pc code 521) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 521) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 521) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 522) (movR64M64Effect (π.pc code 522) 7 (.sib 4 none 0 (.d32 0xa0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 522) (ForAllInputs (DataLoadPre (π.pc code 522) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 522) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 522) 7 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 523) (movapsXmmXmmEffect (π.pc code 523) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 60) (.exec (π.pc code 523) (fun s => s.RIP = (π.pc code 523)) (movapsXmmXmmEffect (π.pc code 523) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 61) (.out (π.pc code 524) (shufpsXmmXmmImm8Effect (π.pc code 524) 4 1 1 0x0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 524) (fun s => s.RIP = (π.pc code 524)) (shufpsXmmXmmImm8Effect (π.pc code 524) 4 1 1 0x0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[59, 59]
    (.letOp (n := 63) (.out (π.pc code 525) (leaR64Effect (π.pc code 525) 2 (.sib 0 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0, .gpr 7] []) (.reg (.gpr 2))) #v[55, 57]
    (.letOp (n := 64) (.exec (π.pc code 525) (fun s => s.RIP = (π.pc code 525)) (leaR64Effect (π.pc code 525) 2 (.sib 0 (some 7) 0 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 57]
    (.letOp (n := 65) (.exec (π.pc code 526) (fun s => s.RIP = (π.pc code 526)) (fun _ => nopEffect (π.pc code 526) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 527) (fun s => s.RIP = (π.pc code 527)) (fun _ => nopEffect (π.pc code 527) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 528) (fun s => s.RIP = (π.pc code 528)) (fun _ => nopEffect (π.pc code 528) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 72, RegMap.args [(0, 55), (2, 63), (3, 3), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 517) (cmpMImm8Effect (π.pc code 517) 5 32 (.sib 4 none 0 (.d8 0x4c)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 517) (cmpMImm8Effect (π.pc code 517) 5 32 (.sib 4 none 0 (.d8 0x4c)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 517) (ForAllInputs (DataLoadPre (π.pc code 517) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 517) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 517) 5 32 (.sib 4 none 0 (.d8 0x4c)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 518) (movR32M32LowEffect (π.pc code 518) 3 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 518) (ForAllInputs (DataLoadPre (π.pc code 518) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 518) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 518) 3 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 519) (movR64R64Effect (π.pc code 519) 9 15) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15] []) (.reg (.gpr 9))) #v[15]
    (.letOp (n := 61) (.exec (π.pc code 519) (fun s => s.RIP = (π.pc code 519)) (movR64R64Effect (π.pc code 519) 9 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 62) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 62) ⟨.local 163, RegMap.args [(3, 58), (4, 4), (5, 5), (9, 60), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 71, RegMap.args [(3, 58), (4, 4), (5, 5), (9, 60), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 512) (movssXmmM32Effect (π.pc code 512) 6 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 4] []) (.reg (.xmm 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 512) (ForAllInputs (DataLoadPre (π.pc code 512) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 512) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 512) 6 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 513) (ForAllInputs (DataStorePre (π.pc code 513) (fun s => AddrMode.addr (.base 3 (.d8 0xfc)) s ((π.pc code 513) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 513) 5 0 (.base 3 (.d8 0xfc))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.letOp (n := 58) (.out (π.pc code 514) (addssXmmXmmEffect (π.pc code 514) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 59) (.out (π.pc code 514) (addssXmmXmmEffect (π.pc code 514) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 514) (FpMasked (fun s => s.RIP = (π.pc code 514))) (addssXmmXmmEffect (π.pc code 514) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 61) (.out (π.pc code 515) (cmpR64R64Effect (π.pc code 515) 13 3) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 3] []) (.flag .ZF)) #v[13, 3]
    (.letOp (n := 62) (.exec (π.pc code 515) (fun s => s.RIP = (π.pc code 515)) (cmpR64R64Effect (π.pc code 515) 13 3) (Reg.operands [.gpr 13, .gpr 3] [])) #v[13, 3]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 507) (movssXmmM32Effect (π.pc code 507) 4 0 (.base 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 3] []) (.reg (.xmm 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 507) (ForAllInputs (DataLoadPre (π.pc code 507) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 507) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 507) 4 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 508) (subssXmmM32Effect (π.pc code 508) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[55, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 508) (subssXmmM32Effect (π.pc code 508) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[55, 39, 4]
    (.letOp (n := 59) (.exec (π.pc code 508) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 508) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 508) + BitVec.ofNat 64 6)) 4))) (subssXmmM32Effect (π.pc code 508) 6 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.letOp (n := 60) (.exec (π.pc code 509) (ForAllInputs (DataStorePre (π.pc code 509) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 509) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 509) 6 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[25, 4]
    (.letOp (n := 61) (.out (π.pc code 510) (addR64Imm8Effect (π.pc code 510) 3 0x4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 510) (fun s => s.RIP = (π.pc code 510)) (addR64Imm8Effect (π.pc code 510) 3 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 511) (callEffect (fun _ => (π.sym "expf")) (π.pc code 512)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 511) (ForAllInputs (DataPushPre (π.pc code 511))) (callEffect (fun _ => (π.sym "expf")) (π.pc code 512)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 512⟩) #v[]
    (.terminate (.call ⟨.fn "expf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 61), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 69, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 500) (movR64M64Effect (π.pc code 500) 15 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 500) (ForAllInputs (DataLoadPre (π.pc code 500) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 500) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 500) 15 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 501) (ForAllInputs (DataStorePre (π.pc code 501) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 501) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 501) 3 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.letOp (n := 58) (.out (π.pc code 502) (pxorXmmXmmEffect (π.pc code 502) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 59) (.exec (π.pc code 502) (fun s => s.RIP = (π.pc code 502)) (pxorXmmXmmEffect (π.pc code 502) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 60) (.exec (π.pc code 503) (ForAllInputs (DataStorePre (π.pc code 503) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 503) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 503) 6 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 61) (.out (π.pc code 504) (movR64R64Effect (π.pc code 504) 3 15) (EffectPart.reads (.reg (.gpr 3)) [.gpr 15] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 504) (fun s => s.RIP = (π.pc code 504)) (movR64R64Effect (π.pc code 504) 3 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 505) (movR64R64Effect (π.pc code 505) 15 9) (EffectPart.reads (.reg (.gpr 15)) [.gpr 9] []) (.reg (.gpr 15))) #v[9]
    (.letOp (n := 64) (.exec (π.pc code 505) (fun s => s.RIP = (π.pc code 505)) (movR64R64Effect (π.pc code 505) 15 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 65) (.exec (π.pc code 506) (fun s => s.RIP = (π.pc code 506)) (fun _ => nopEffect (π.pc code 506) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 61), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (24, 24), (25, 58), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 494) (movssXmmM32Effect (π.pc code 494) 5 0 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 494) (ForAllInputs (DataLoadPre (π.pc code 494) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 494) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 494) 5 0 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 495) (addR64Imm8Effect (π.pc code 495) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 495) (fun s => s.RIP = (π.pc code 495)) (addR64Imm8Effect (π.pc code 495) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 496) (maxssXmmXmmEffect (π.pc code 496) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 496) (maxssXmmXmmEffect (π.pc code 496) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 496) (FpMasked (fun s => s.RIP = (π.pc code 496))) (maxssXmmXmmEffect (π.pc code 496) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 497) (movapsXmmXmmEffect (π.pc code 497) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (movapsXmmXmmEffect (π.pc code 497) 3 1 0) (Reg.operands [.xmm 0] [])) #v[60]
    (.letOp (n := 64) (.out (π.pc code 498) (cmpR64R64Effect (π.pc code 498) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 57]
    (.letOp (n := 65) (.exec (π.pc code 498) (fun s => s.RIP = (π.pc code 498)) (cmpR64R64Effect (π.pc code 498) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 66, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 64), (22, 22), (23, 60), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 67, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 64), (22, 22), (23, 60), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 491) (movR64M64Effect (π.pc code 491) 7 (.sib 4 none 0 (.d32 0x98))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 491) (ForAllInputs (DataLoadPre (π.pc code 491) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s ((π.pc code 491) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 491) 7 (.sib 4 none 0 (.d32 0x98))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 492) (leaR64Effect (π.pc code 492) 2 (.sib 0 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0, .gpr 7] []) (.reg (.gpr 2))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 492) (fun s => s.RIP = (π.pc code 492)) (leaR64Effect (π.pc code 492) 2 (.sib 0 (some 7) 0 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 55]
    (.letOp (n := 59) (.exec (π.pc code 493) (fun s => s.RIP = (π.pc code 493)) (fun _ => nopEffect (π.pc code 493) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 487) (movR64M64Effect (π.pc code 487) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 487) (ForAllInputs (DataLoadPre (π.pc code 487) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 487) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 487) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 488) (cmpMImm8Effect (π.pc code 488) 5 32 (.sib 4 none 0 (.d8 0x58)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 488) (cmpMImm8Effect (π.pc code 488) 5 32 (.sib 4 none 0 (.d8 0x58)) 0x1) (EffectPart.reads (.flag .SF) [.gpr 4] []) (.flag .SF)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 488) (cmpMImm8Effect (π.pc code 488) 5 32 (.sib 4 none 0 (.d8 0x58)) 0x1) (EffectPart.reads (.flag .OF) [.gpr 4] []) (.flag .OF)) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 488) (ForAllInputs (DataLoadPre (π.pc code 488) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 488) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 488) 5 32 (.sib 4 none 0 (.d8 0x58)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 489) (movssXmmM32Effect (π.pc code 489) 4 1 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 489) (ForAllInputs (DataLoadPre (π.pc code 489) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 489) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 489) 4 1 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 63) ⟨.local 67, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (20, 58), (21, 59), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 65, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (20, 58), (21, 59), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 481) (movR64R64Effect (π.pc code 481) 9 14) (EffectPart.reads (.reg (.gpr 9)) [.gpr 14] []) (.reg (.gpr 9))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 481) (fun s => s.RIP = (π.pc code 481)) (movR64R64Effect (π.pc code 481) 9 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 482) (movR32R32Effect (π.pc code 482) 3 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 12] []) (.reg (.gpr 3))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 482) (fun s => s.RIP = (π.pc code 482)) (movR32R32Effect (π.pc code 482) 3 3 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 483) (movR64M64Effect (π.pc code 483) 5 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 483) (ForAllInputs (DataLoadPre (π.pc code 483) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 483) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 483) 5 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 484) (movR64M64Effect (π.pc code 484) 14 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 484) (ForAllInputs (DataLoadPre (π.pc code 484) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 484) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 484) 14 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 485) (movR64M64Effect (π.pc code 485) 12 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 485) (ForAllInputs (DataLoadPre (π.pc code 485) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 485) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 485) 12 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (fun _ => nopEffect (π.pc code 486) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 64, RegMap.args [(1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 63), (13, 13), (14, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 478) (xorR32R32Effect (π.pc code 478) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 478) (fun s => s.RIP = (π.pc code 478)) (xorR32R32Effect (π.pc code 478) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 479) (pxorXmmXmmEffect (π.pc code 479) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 479) (fun s => s.RIP = (π.pc code 479)) (pxorXmmXmmEffect (π.pc code 479) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.terminate (.br ⟨.local 54, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 476) (cmpMImm8Effect (π.pc code 476) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 476) (cmpMImm8Effect (π.pc code 476) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 476) (ForAllInputs (DataLoadPre (π.pc code 476) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 476) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 476) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 51, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 62, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 473) (pxorXmmXmmEffect (π.pc code 473) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 473) (fun s => s.RIP = (π.pc code 473)) (pxorXmmXmmEffect (π.pc code 473) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 474) (testR32R32Effect (π.pc code 474) 2 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 58) (.out (π.pc code 474) (testR32R32Effect (π.pc code 474) 2 3 3) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 3] []) (.flag .SF)) #v[3, 3]
    (.letOp (n := 59) (.out (π.pc code 474) (testR32R32Effect (π.pc code 474) 2 3 3) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 3] []) (.flag .OF)) #v[3, 3]
    (.letOp (n := 60) (.exec (π.pc code 474) (fun s => s.RIP = (π.pc code 474)) (testR32R32Effect (π.pc code 474) 2 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 59, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 61, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 466) (divssXmmXmmEffect (π.pc code 466) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 466) (divssXmmXmmEffect (π.pc code 466) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 466) (FpMasked (fun s => s.RIP = (π.pc code 466))) (divssXmmXmmEffect (π.pc code 466) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 467) (movR64M64Effect (π.pc code 467) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 467) (ForAllInputs (DataLoadPre (π.pc code 467) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 467) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 467) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 468) (addR64Imm8Effect (π.pc code 468) 10 0x4) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 61) (.exec (π.pc code 468) (fun s => s.RIP = (π.pc code 468)) (addR64Imm8Effect (π.pc code 468) 10 0x4) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 62) (.out (π.pc code 469) (addR64R64Effect (π.pc code 469) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 58]
    (.letOp (n := 63) (.exec (π.pc code 469) (fun s => s.RIP = (π.pc code 469)) (addR64R64Effect (π.pc code 469) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 58]
    (.letOp (n := 64) (.exec (π.pc code 470) (ForAllInputs (DataStorePre (π.pc code 470) (fun s => AddrMode.addr (.base 10 (.d8 0xfc)) s ((π.pc code 470) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 470) 6 1 (.base 10 (.d8 0xfc))) (Reg.operands [.xmm 1, .gpr 10] [])) #v[56, 60]
    (.letOp (n := 65) (.out (π.pc code 471) (cmpR64R64Effect (π.pc code 471) 10 13) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 13] []) (.flag .ZF)) #v[60, 13]
    (.letOp (n := 66) (.exec (π.pc code 471) (fun s => s.RIP = (π.pc code 471)) (cmpR64R64Effect (π.pc code 471) 10 13) (Reg.operands [.gpr 10, .gpr 13] [])) #v[60, 13]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 64, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 60), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 60, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 62), (8, 8), (9, 9), (10, 60), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 464) (movapsXmmXmmEffect (π.pc code 464) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[25]
    (.letOp (n := 56) (.exec (π.pc code 464) (fun s => s.RIP = (π.pc code 464)) (movapsXmmXmmEffect (π.pc code 464) 3 0 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 57) (.out (π.pc code 465) (sqrtssXmmXmmEffect (π.pc code 465) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 465) (sqrtssXmmXmmEffect (π.pc code 465) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 59) (.exec (π.pc code 465) (FpMasked (fun s => s.RIP = (π.pc code 465))) (sqrtssXmmXmmEffect (π.pc code 465) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.terminate (.br ⟨.local 59, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 461) (pxorXmmXmmEffect (π.pc code 461) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (pxorXmmXmmEffect (π.pc code 461) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 462) (ucomissXmmXmmEffect (π.pc code 462) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 462) (ucomissXmmXmmEffect (π.pc code 462) 3 0 2) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 2, .mxcsr] []) (.flag .CF)) #v[55, 25, 39]
    (.letOp (n := 59) (.out (π.pc code 462) (ucomissXmmXmmEffect (π.pc code 462) 3 0 2) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 2, .mxcsr] []) (.flag .ZF)) #v[55, 25, 39]
    (.letOp (n := 60) (.exec (π.pc code 462) (FpMasked (fun s => s.RIP = (π.pc code 462))) (ucomissXmmXmmEffect (π.pc code 462) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 61) (.pure (condOp 7)) #v[58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 158, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 455) (cdqeEffect (π.pc code 455) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 455) (fun s => s.RIP = (π.pc code 455)) (cdqeEffect (π.pc code 455) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 456) (leaR64Effect (π.pc code 456) 2 (.sib 0 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0, .gpr 14] []) (.reg (.gpr 2))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 456) (fun s => s.RIP = (π.pc code 456)) (leaR64Effect (π.pc code 456) 2 (.sib 0 (some 14) 0 .none)) (Reg.operands [.gpr 0, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 457) (addR64R64Effect (π.pc code 457) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 457) (fun s => s.RIP = (π.pc code 457)) (addR64R64Effect (π.pc code 457) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.out (π.pc code 458) (movssXmmM32Effect (π.pc code 458) 6 0 (.sib 15 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 15, .gpr 2] []) (.reg (.xmm 0))) #v[15, 57]
    (.letOp (n := 62) (.exec (π.pc code 458) (ForAllInputs (DataLoadPre (π.pc code 458) (fun s => AddrMode.addr (.sib 15 (some 2) 2 .none) s ((π.pc code 458) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 458) 6 0 (.sib 15 (some 2) 2 .none)) (Reg.operands [.gpr 15, .gpr 2] [])) #v[15, 57]
    (.letOp (n := 63) (.out (π.pc code 459) (mulssXmmM32Effect (π.pc code 459) 6 0 (.sib 11 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 11, .gpr 0] []) (.reg (.mxcsr))) #v[61, 39, 11, 59]
    (.letOp (n := 64) (.out (π.pc code 459) (mulssXmmM32Effect (π.pc code 459) 6 0 (.sib 11 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 11, .gpr 0] []) (.reg (.xmm 0))) #v[61, 39, 11, 59]
    (.letOp (n := 65) (.exec (π.pc code 459) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 459) (fun s => AddrMode.addr (.sib 11 (some 0) 2 .none) s ((π.pc code 459) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 459) 6 0 (.sib 11 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 11, .gpr 0] [])) #v[61, 39, 11, 59]
    (.letOp (n := 66) (.out (π.pc code 460) (addssXmmXmmEffect (π.pc code 460) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 64, 63]
    (.letOp (n := 67) (.out (π.pc code 460) (addssXmmXmmEffect (π.pc code 460) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 64, 63]
    (.letOp (n := 68) (.exec (π.pc code 460) (FpMasked (fun s => s.RIP = (π.pc code 460))) (addssXmmXmmEffect (π.pc code 460) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 64, 63]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 67), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 446) (movsxdR64R32Effect (π.pc code 446) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 446) (fun s => s.RIP = (π.pc code 446)) (movsxdR64R32Effect (π.pc code 446) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 447) (addR32Imm8Effect (π.pc code 447) 3 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 447) (fun s => s.RIP = (π.pc code 447)) (addR32Imm8Effect (π.pc code 447) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 448) (leaR64Effect (π.pc code 448) 1 (.sib 14 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14, .gpr 2] []) (.reg (.gpr 1))) #v[14, 55]
    (.letOp (n := 60) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (leaR64Effect (π.pc code 448) 1 (.sib 14 (some 2) 0 .none)) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 55]
    (.letOp (n := 61) (.out (π.pc code 449) (addR64R64Effect (π.pc code 449) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[55, 7]
    (.letOp (n := 62) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (addR64R64Effect (π.pc code 449) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 63) (.out (π.pc code 450) (movssXmmM32Effect (π.pc code 450) 6 0 (.sib 15 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 15, .gpr 1] []) (.reg (.xmm 0))) #v[15, 59]
    (.letOp (n := 64) (.exec (π.pc code 450) (ForAllInputs (DataLoadPre (π.pc code 450) (fun s => AddrMode.addr (.sib 15 (some 1) 2 .none) s ((π.pc code 450) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 450) 6 0 (.sib 15 (some 1) 2 .none)) (Reg.operands [.gpr 15, .gpr 1] [])) #v[15, 59]
    (.letOp (n := 65) (.out (π.pc code 451) (mulssXmmM32Effect (π.pc code 451) 6 0 (.sib 11 (some 2) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 11, .gpr 2] []) (.reg (.mxcsr))) #v[63, 39, 11, 61]
    (.letOp (n := 66) (.out (π.pc code 451) (mulssXmmM32Effect (π.pc code 451) 6 0 (.sib 11 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 11, .gpr 2] []) (.reg (.xmm 0))) #v[63, 39, 11, 61]
    (.letOp (n := 67) (.exec (π.pc code 451) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 451) (fun s => AddrMode.addr (.sib 11 (some 2) 2 .none) s ((π.pc code 451) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 451) 6 0 (.sib 11 (some 2) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 11, .gpr 2] [])) #v[63, 39, 11, 61]
    (.letOp (n := 68) (.out (π.pc code 452) (addssXmmXmmEffect (π.pc code 452) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 66, 65]
    (.letOp (n := 69) (.out (π.pc code 452) (addssXmmXmmEffect (π.pc code 452) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 66, 65]
    (.letOp (n := 70) (.exec (π.pc code 452) (FpMasked (fun s => s.RIP = (π.pc code 452))) (addssXmmXmmEffect (π.pc code 452) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 66, 65]
    (.letOp (n := 71) (.out (π.pc code 453) (cmpR32R32Effect (π.pc code 453) 2 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 57]
    (.letOp (n := 72) (.out (π.pc code 453) (cmpR32R32Effect (π.pc code 453) 2 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 57]
    (.letOp (n := 73) (.out (π.pc code 453) (cmpR32R32Effect (π.pc code 453) 2 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 57]
    (.letOp (n := 74) (.exec (π.pc code 453) (fun s => s.RIP = (π.pc code 453)) (cmpR32R32Effect (π.pc code 453) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 57]
    (.letOp (n := 75) (.pure (condOp 14)) #v[71, 72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 57, RegMap.args [(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 56, RegMap.args [(0, 57), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 437) (movsxdR64R32Effect (π.pc code 437) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 437) (fun s => s.RIP = (π.pc code 437)) (movsxdR64R32Effect (π.pc code 437) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 438) (leaR64Effect (π.pc code 438) 1 (.sib 7 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7, .gpr 2] []) (.reg (.gpr 1))) #v[7, 55]
    (.letOp (n := 58) (.exec (π.pc code 438) (fun s => s.RIP = (π.pc code 438)) (leaR64Effect (π.pc code 438) 1 (.sib 7 (some 2) 0 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 55]
    (.letOp (n := 59) (.out (π.pc code 439) (addR64R64Effect (π.pc code 439) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 14] []) (.reg (.gpr 2))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 439) (fun s => s.RIP = (π.pc code 439)) (addR64R64Effect (π.pc code 439) 2 14) (Reg.operands [.gpr 2, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 440) (movssXmmM32Effect (π.pc code 440) 6 0 (.sib 11 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 11, .gpr 1] []) (.reg (.xmm 0))) #v[11, 57]
    (.letOp (n := 62) (.exec (π.pc code 440) (ForAllInputs (DataLoadPre (π.pc code 440) (fun s => AddrMode.addr (.sib 11 (some 1) 2 .none) s ((π.pc code 440) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 440) 6 0 (.sib 11 (some 1) 2 .none)) (Reg.operands [.gpr 11, .gpr 1] [])) #v[11, 57]
    (.letOp (n := 63) (.out (π.pc code 441) (mulssXmmM32Effect (π.pc code 441) 6 0 (.sib 15 (some 2) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 15, .gpr 2] []) (.reg (.mxcsr))) #v[61, 39, 15, 59]
    (.letOp (n := 64) (.out (π.pc code 441) (mulssXmmM32Effect (π.pc code 441) 6 0 (.sib 15 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 15, .gpr 2] []) (.reg (.xmm 0))) #v[61, 39, 15, 59]
    (.letOp (n := 65) (.exec (π.pc code 441) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 441) (fun s => AddrMode.addr (.sib 15 (some 2) 2 .none) s ((π.pc code 441) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 441) 6 0 (.sib 15 (some 2) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 15, .gpr 2] [])) #v[61, 39, 15, 59]
    (.letOp (n := 66) (.out (π.pc code 442) (leaR32Effect (π.pc code 442) 3 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 442) (fun s => s.RIP = (π.pc code 442)) (leaR32Effect (π.pc code 442) 3 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.out (π.pc code 443) (addssXmmXmmEffect (π.pc code 443) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 64, 63]
    (.letOp (n := 69) (.out (π.pc code 443) (addssXmmXmmEffect (π.pc code 443) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 64, 63]
    (.letOp (n := 70) (.exec (π.pc code 443) (FpMasked (fun s => s.RIP = (π.pc code 443))) (addssXmmXmmEffect (π.pc code 443) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 64, 63]
    (.letOp (n := 71) (.out (π.pc code 444) (cmpR32R32Effect (π.pc code 444) 2 3 2) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 2] []) (.flag .ZF)) #v[3, 66]
    (.letOp (n := 72) (.out (π.pc code 444) (cmpR32R32Effect (π.pc code 444) 2 3 2) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 2] []) (.flag .SF)) #v[3, 66]
    (.letOp (n := 73) (.out (π.pc code 444) (cmpR32R32Effect (π.pc code 444) 2 3 2) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 2] []) (.flag .OF)) #v[3, 66]
    (.letOp (n := 74) (.exec (π.pc code 444) (fun s => s.RIP = (π.pc code 444)) (cmpR32R32Effect (π.pc code 444) 2 3 2) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 66]
    (.letOp (n := 75) (.pure (condOp 14)) #v[71, 72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 57, RegMap.args [(0, 0), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 64), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 57), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 64), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 433) (movR32R32Effect (π.pc code 433) 2 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 433) (fun s => s.RIP = (π.pc code 433)) (movR32R32Effect (π.pc code 433) 2 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 434) (andR32Imm8Effect (π.pc code 434) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 434) (fun s => s.RIP = (π.pc code 434)) (andR32Imm8Effect (π.pc code 434) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 435) (testR8Imm8LowEffect (π.pc code 435) 3 0x3) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 435) (fun s => s.RIP = (π.pc code 435)) (testR8Imm8LowEffect (π.pc code 435) 3 0x3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 57, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 54, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 418) (movupsXmmM128Effect (π.pc code 418) 4 0 (.sib 6 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 6, .gpr 0] []) (.reg (.xmm 0))) #v[6, 0]
    (.letOp (n := 56) (.exec (π.pc code 418) (ForAllInputs (DataLoadPre (π.pc code 418) (fun s => AddrMode.addr (.sib 6 (some 0) 0 .none) s ((π.pc code 418) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 418) 4 0 (.sib 6 (some 0) 0 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 57) (.out (π.pc code 419) (movupsXmmM128Effect (π.pc code 419) 4 5 (.sib 1 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 5)) [.gpr 1, .gpr 0] []) (.reg (.xmm 5))) #v[1, 0]
    (.letOp (n := 58) (.exec (π.pc code 419) (ForAllInputs (DataLoadPre (π.pc code 419) (fun s => AddrMode.addr (.sib 1 (some 0) 0 .none) s ((π.pc code 419) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 419) 4 5 (.sib 1 (some 0) 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 59) (.out (π.pc code 420) (addR64Imm8Effect (π.pc code 420) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (addR64Imm8Effect (π.pc code 420) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 421) (mulpsXmmXmmEffect (π.pc code 421) 3 0 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[55, 57, 39]
    (.letOp (n := 62) (.out (π.pc code 421) (mulpsXmmXmmEffect (π.pc code 421) 3 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 5, .mxcsr] []) (.reg (.xmm 0))) #v[55, 57, 39]
    (.letOp (n := 63) (.exec (π.pc code 421) (FpMasked (fun s => s.RIP = (π.pc code 421))) (mulpsXmmXmmEffect (π.pc code 421) 3 0 5) (Reg.operands [.xmm 0, .xmm 5, .mxcsr] [])) #v[55, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 422) (addssXmmXmmEffect (π.pc code 422) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 62, 61]
    (.letOp (n := 65) (.out (π.pc code 422) (addssXmmXmmEffect (π.pc code 422) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 62, 61]
    (.letOp (n := 66) (.exec (π.pc code 422) (FpMasked (fun s => s.RIP = (π.pc code 422))) (addssXmmXmmEffect (π.pc code 422) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 62, 61]
    (.letOp (n := 67) (.out (π.pc code 423) (movapsXmmXmmEffect (π.pc code 423) 3 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 0] []) (.reg (.xmm 3))) #v[62]
    (.letOp (n := 68) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (movapsXmmXmmEffect (π.pc code 423) 3 3 0) (Reg.operands [.xmm 0] [])) #v[62]
    (.letOp (n := 69) (.out (π.pc code 424) (movapsXmmXmmEffect (π.pc code 424) 3 7 0) (EffectPart.reads (.reg (.xmm 7)) [.xmm 0] []) (.reg (.xmm 7))) #v[62]
    (.letOp (n := 70) (.exec (π.pc code 424) (fun s => s.RIP = (π.pc code 424)) (movapsXmmXmmEffect (π.pc code 424) 3 7 0) (Reg.operands [.xmm 0] [])) #v[62]
    (.letOp (n := 71) (.out (π.pc code 425) (shufpsXmmXmmImm8Effect (π.pc code 425) 4 3 0 0x55) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 0] []) (.reg (.xmm 3))) #v[67, 62]
    (.letOp (n := 72) (.exec (π.pc code 425) (fun s => s.RIP = (π.pc code 425)) (shufpsXmmXmmImm8Effect (π.pc code 425) 4 3 0 0x55) (Reg.operands [.xmm 3, .xmm 0] [])) #v[67, 62]
    (.letOp (n := 73) (.out (π.pc code 426) (unpckhpsXmmXmmEffect (π.pc code 426) 3 7 0) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 0] []) (.reg (.xmm 7))) #v[69, 62]
    (.letOp (n := 74) (.exec (π.pc code 426) (fun s => s.RIP = (π.pc code 426)) (unpckhpsXmmXmmEffect (π.pc code 426) 3 7 0) (Reg.operands [.xmm 7, .xmm 0] [])) #v[69, 62]
    (.letOp (n := 75) (.out (π.pc code 427) (shufpsXmmXmmImm8Effect (π.pc code 427) 4 0 0 0xff) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[62, 62]
    (.letOp (n := 76) (.exec (π.pc code 427) (fun s => s.RIP = (π.pc code 427)) (shufpsXmmXmmImm8Effect (π.pc code 427) 4 0 0 0xff) (Reg.operands [.xmm 0, .xmm 0] [])) #v[62, 62]
    (.letOp (n := 77) (.out (π.pc code 428) (addssXmmXmmEffect (π.pc code 428) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[65, 71, 64]
    (.letOp (n := 78) (.out (π.pc code 428) (addssXmmXmmEffect (π.pc code 428) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[65, 71, 64]
    (.letOp (n := 79) (.exec (π.pc code 428) (FpMasked (fun s => s.RIP = (π.pc code 428))) (addssXmmXmmEffect (π.pc code 428) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[65, 71, 64]
    (.letOp (n := 80) (.out (π.pc code 429) (addssXmmXmmEffect (π.pc code 429) 4 1 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[78, 73, 77]
    (.letOp (n := 81) (.out (π.pc code 429) (addssXmmXmmEffect (π.pc code 429) 4 1 7) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.xmm 1))) #v[78, 73, 77]
    (.letOp (n := 82) (.exec (π.pc code 429) (FpMasked (fun s => s.RIP = (π.pc code 429))) (addssXmmXmmEffect (π.pc code 429) 4 1 7) (Reg.operands [.xmm 1, .xmm 7, .mxcsr] [])) #v[78, 73, 77]
    (.letOp (n := 83) (.out (π.pc code 430) (addssXmmXmmEffect (π.pc code 430) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[81, 75, 80]
    (.letOp (n := 84) (.out (π.pc code 430) (addssXmmXmmEffect (π.pc code 430) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[81, 75, 80]
    (.letOp (n := 85) (.exec (π.pc code 430) (FpMasked (fun s => s.RIP = (π.pc code 430))) (addssXmmXmmEffect (π.pc code 430) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[81, 75, 80]
    (.letOp (n := 86) (.out (π.pc code 431) (cmpR64R64Effect (π.pc code 431) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 59]
    (.letOp (n := 87) (.exec (π.pc code 431) (fun s => s.RIP = (π.pc code 431)) (cmpR64R64Effect (π.pc code 431) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 59]
    (.letOp (n := 88) (.pure (condOp 5)) #v[86]
    (.terminate (.condBr (Fin.last 88) ⟨.local 52, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 86), (22, 22), (23, 75), (24, 84), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89⟩ ⟨.local 53, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 86), (22, 22), (23, 75), (24, 84), (25, 25), (26, 71), (27, 27), (28, 57), (29, 29), (30, 73), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89⟩)))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 407) (movR64M64Effect (π.pc code 407) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 407) (ForAllInputs (DataLoadPre (π.pc code 407) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 407) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 407) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 408) (movR32M32LowEffect (π.pc code 408) 2 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 408) (ForAllInputs (DataLoadPre (π.pc code 408) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 408) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 408) 2 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 409) (leaR64Effect (π.pc code 409) 1 (.sib 11 (some 7) 2 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 11, .gpr 7] []) (.reg (.gpr 1))) #v[11, 7]
    (.letOp (n := 60) (.exec (π.pc code 409) (fun s => s.RIP = (π.pc code 409)) (leaR64Effect (π.pc code 409) 1 (.sib 11 (some 7) 2 .none)) (Reg.operands [.gpr 11, .gpr 7] [])) #v[11, 7]
    (.letOp (n := 61) (.out (π.pc code 410) (pxorXmmXmmEffect (π.pc code 410) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 62) (.exec (π.pc code 410) (fun s => s.RIP = (π.pc code 410)) (pxorXmmXmmEffect (π.pc code 410) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 63) (.out (π.pc code 411) (leaR64Effect (π.pc code 411) 6 (.sib 15 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 0] []) (.reg (.gpr 6))) #v[15, 55]
    (.letOp (n := 64) (.exec (π.pc code 411) (fun s => s.RIP = (π.pc code 411)) (leaR64Effect (π.pc code 411) 6 (.sib 15 (some 0) 0 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 65) (.out (π.pc code 412) (shlR64Effect (π.pc code 412) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 412) (fun s => s.RIP = (π.pc code 412)) (shlR64Effect (π.pc code 412) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 413) (xorR32R32Effect (π.pc code 413) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 413) (fun s => s.RIP = (π.pc code 413)) (xorR32R32Effect (π.pc code 413) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 414) (fun s => s.RIP = (π.pc code 414)) (fun _ => nopEffect (π.pc code 414) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.exec (π.pc code 415) (fun s => s.RIP = (π.pc code 415)) (fun _ => nopEffect (π.pc code 415) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.exec (π.pc code 416) (fun s => s.RIP = (π.pc code 416)) (fun _ => nopEffect (π.pc code 416) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 417) (fun s => s.RIP = (π.pc code 417)) (fun _ => nopEffect (π.pc code 417) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 52, RegMap.args [(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 406) (fun s => s.RIP = (π.pc code 406)) (fun _ => nopEffect (π.pc code 406) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 51, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (29, 29), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 404) (cmpMImm8Effect (π.pc code 404) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 404) (cmpMImm8Effect (π.pc code 404) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 404) (ForAllInputs (DataLoadPre (π.pc code 404) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 404) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 404) 5 32 (.sib 4 none 0 (.d8 0x28)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 62, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 50, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 403) (movR64R64Effect (π.pc code 403) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 403) (fun s => s.RIP = (π.pc code 403)) (movR64R64Effect (π.pc code 403) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 49, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 387) (movR32R32Effect (π.pc code 387) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 387) (fun s => s.RIP = (π.pc code 387)) (movR32R32Effect (π.pc code 387) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 388) (pxorXmmXmmEffect (π.pc code 388) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 388) (fun s => s.RIP = (π.pc code 388)) (pxorXmmXmmEffect (π.pc code 388) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 59) (.out (π.pc code 389) (movR64M64Effect (π.pc code 389) 11 (.base 7 (.d32 0xf8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 7] []) (.reg (.gpr 11))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 389) (ForAllInputs (DataLoadPre (π.pc code 389) (fun s => AddrMode.addr (.base 7 (.d32 0xf8)) s ((π.pc code 389) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 389) 11 (.base 7 (.d32 0xf8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 390) (movR64R64Effect (π.pc code 390) 5 1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 1] []) (.reg (.gpr 5))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (movR64R64Effect (π.pc code 390) 5 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 391) (cdqEffect (π.pc code 391) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 391) (fun s => s.RIP = (π.pc code 391)) (cdqEffect (π.pc code 391) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 392) (cvtsi2ssXmmR32Effect (π.pc code 392) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .gpr 3, .mxcsr] []) (.reg (.mxcsr))) #v[57, 3, 39]
    (.letOp (n := 66) (.out (π.pc code 392) (cvtsi2ssXmmR32Effect (π.pc code 392) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .gpr 3, .mxcsr] []) (.reg (.xmm 2))) #v[57, 3, 39]
    (.letOp (n := 67) (.exec (π.pc code 392) (FpMasked (fun s => s.RIP = (π.pc code 392))) (cvtsi2ssXmmR32Effect (π.pc code 392) 4 2 3) (Reg.operands [.xmm 2, .gpr 3, .mxcsr] [])) #v[57, 3, 39]
    (.letOp (n := 68) (.out (π.pc code 393) (movR64R64Effect (π.pc code 393) 10 1) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1] []) (.reg (.gpr 10))) #v[1]
    (.letOp (n := 69) (.exec (π.pc code 393) (fun s => s.RIP = (π.pc code 393)) (movR64R64Effect (π.pc code 393) 10 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 70) (.out (π.pc code 394) (idivM32Effect (π.pc code 394) 7 (.sib 4 none 0 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0, .gpr 4] []) (.reg (.gpr 2))) #v[63, 55, 4]
    (.letOp (n := 71) (.out (π.pc code 394) (idivM32Effect (π.pc code 394) 7 (.sib 4 none 0 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0, .gpr 4] []) (.reg (.gpr 0))) #v[63, 55, 4]
    (.letOp (n := 72) (.exec (π.pc code 394) (ForAllInputs (DivPre (DataLoadPre (π.pc code 394) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x8c)) s ((π.pc code 394) + BitVec.ofNat 64 7)) 4) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ( (Operand.mem (AddrMode.addr (.sib 4 none 0 (.d32 0x8c)) s ((π.pc code 394) + BitVec.ofNat 64 7)) : Operand 32).read s)))) (idivM32Effect (π.pc code 394) 7 (.sib 4 none 0 (.d32 0x8c))) (Reg.operands [.gpr 2, .gpr 0, .gpr 4] [])) #v[63, 55, 4]
    (.letOp (n := 73) (.out (π.pc code 395) (imulR32R32Effect (π.pc code 395) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[71, 3]
    (.letOp (n := 74) (.exec (π.pc code 395) (fun s => s.RIP = (π.pc code 395)) (imulR32R32Effect (π.pc code 395) 3 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[71, 3]
    (.letOp (n := 75) (.out (π.pc code 396) (movsxdR64R32Effect (π.pc code 396) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (movsxdR64R32Effect (π.pc code 396) 3 12 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 397) (movR64M64Effect (π.pc code 397) 0 (.sib 4 none 0 (.d32 0x80))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 78) (.exec (π.pc code 397) (ForAllInputs (DataLoadPre (π.pc code 397) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 397) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 397) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 79) (.out (π.pc code 398) (addR64R64Effect (π.pc code 398) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[75, 77]
    (.letOp (n := 80) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (addR64R64Effect (π.pc code 398) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[75, 77]
    (.letOp (n := 81) (.out (π.pc code 399) (movR64M64Effect (π.pc code 399) 0 (.sib 4 none 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 82) (.exec (π.pc code 399) (ForAllInputs (DataLoadPre (π.pc code 399) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 399) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 399) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 83) (.out (π.pc code 400) (leaR64Effect (π.pc code 400) 13 (.sib 1 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 1, .gpr 0] []) (.reg (.gpr 13))) #v[1, 81]
    (.letOp (n := 84) (.exec (π.pc code 400) (fun s => s.RIP = (π.pc code 400)) (leaR64Effect (π.pc code 400) 13 (.sib 1 (some 0) 2 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 81]
    (.letOp (n := 85) (.out (π.pc code 401) (testR32R32Effect (π.pc code 401) 2 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 86) (.out (π.pc code 401) (testR32R32Effect (π.pc code 401) 2 3 3) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 3] []) (.flag .SF)) #v[3, 3]
    (.letOp (n := 87) (.out (π.pc code 401) (testR32R32Effect (π.pc code 401) 2 3 3) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 3] []) (.flag .OF)) #v[3, 3]
    (.letOp (n := 88) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (testR32R32Effect (π.pc code 401) 2 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 89) (.pure (condOp 14)) #v[85, 86, 87]
    (.terminate (.condBr (Fin.last 89) ⟨.local 157, RegMap.args [(0, 81), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 79), (13, 83), (14, 14), (15, 15), (19, 85), (20, 86), (21, 87), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 90⟩ ⟨.local 48, RegMap.args [(0, 81), (1, 1), (2, 70), (3, 3), (4, 4), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 68), (11, 59), (12, 79), (13, 83), (14, 14), (15, 15), (19, 85), (20, 86), (21, 87), (22, 22), (23, 23), (24, 24), (25, 66), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 90⟩))))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 371) (movR64M64Effect (π.pc code 371) 7 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 371) (ForAllInputs (DataLoadPre (π.pc code 371) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 371) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 371) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 372) (movR32M32LowEffect (π.pc code 372) 2 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 372) (ForAllInputs (DataLoadPre (π.pc code 372) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 372) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 372) 2 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 373) (movR32M32LowEffect (π.pc code 373) 0 (.base 7 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 373) (ForAllInputs (DataLoadPre (π.pc code 373) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 373) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 373) 0 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 374) (movR64M64Effect (π.pc code 374) 1 (.base 7 (.d32 0xe8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 374) (ForAllInputs (DataLoadPre (π.pc code 374) (fun s => AddrMode.addr (.base 7 (.d32 0xe8)) s ((π.pc code 374) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 374) 1 (.base 7 (.d32 0xe8))) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 375) (movR64M64Effect (π.pc code 375) 15 (.base 7 (.d32 0xd0))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7] []) (.reg (.gpr 15))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 375) (ForAllInputs (DataLoadPre (π.pc code 375) (fun s => AddrMode.addr (.base 7 (.d32 0xd0)) s ((π.pc code 375) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 375) 15 (.base 7 (.d32 0xd0))) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 376) (imulR32R32Effect (π.pc code 376) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[59, 57]
    (.letOp (n := 66) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (imulR32R32Effect (π.pc code 376) 3 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[59, 57]
    (.letOp (n := 67) (.exec (π.pc code 377) (ForAllInputs (DataStorePre (π.pc code 377) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 377) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 377) 1 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 68) (.out (π.pc code 378) (cdqeEffect (π.pc code 378) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 378) (fun s => s.RIP = (π.pc code 378)) (cdqeEffect (π.pc code 378) 2) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 379) (leaR64Effect (π.pc code 379) 1 (.sib 1 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[61, 68]
    (.letOp (n := 71) (.exec (π.pc code 379) (fun s => s.RIP = (π.pc code 379)) (leaR64Effect (π.pc code 379) 1 (.sib 1 (some 0) 2 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[61, 68]
    (.letOp (n := 72) (.exec (π.pc code 380) (ForAllInputs (DataStorePre (π.pc code 380) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 380) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 380) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[68, 4]
    (.letOp (n := 73) (.out (π.pc code 381) (leaR64Effect (π.pc code 381) 0 (.abs (some 14) 2 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 74) (.exec (π.pc code 381) (fun s => s.RIP = (π.pc code 381)) (leaR64Effect (π.pc code 381) 0 (.abs (some 14) 2 0x0)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 75) (.exec (π.pc code 382) (ForAllInputs (DataStorePre (π.pc code 382) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 382) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 382) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[73, 4]
    (.letOp (n := 76) (.out (π.pc code 383) (movR32M32LowEffect (π.pc code 383) 0 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 77) (.exec (π.pc code 383) (ForAllInputs (DataLoadPre (π.pc code 383) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 383) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 383) 0 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 78) (.exec (π.pc code 384) (ForAllInputs (DataStorePre (π.pc code 384) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 384) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 384) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[70, 4]
    (.letOp (n := 79) (.out (π.pc code 385) (testR32R32Effect (π.pc code 385) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[76, 76]
    (.letOp (n := 80) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (testR32R32Effect (π.pc code 385) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[76, 76]
    (.letOp (n := 81) (.pure (condOp 8)) #v[79]
    (.terminate (.condBr (Fin.last 81) ⟨.local 155, RegMap.args [(0, 76), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (20, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ ⟨.local 47, RegMap.args [(0, 76), (1, 70), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (20, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 365) (ForAllInputs (DataStorePre (π.pc code 365) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x114)) s ((π.pc code 365) + BitVec.ofNat 64 8)) 4)) (movM32R32Effect (π.pc code 365) 12 (.sib 4 none 0 (.d32 0x114))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (.letOp (n := 56) (.out (π.pc code 366) (movR32R32Effect (π.pc code 366) 3 3 9) (EffectPart.reads (.reg (.gpr 3)) [.gpr 9] []) (.reg (.gpr 3))) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 366) (fun s => s.RIP = (π.pc code 366)) (movR32R32Effect (π.pc code 366) 3 3 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.out (π.pc code 367) (movR64M64Effect (π.pc code 367) 9 (.sib 4 none 0 (.d32 0xf0))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 367) (ForAllInputs (DataLoadPre (π.pc code 367) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s ((π.pc code 367) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 367) 9 (.sib 4 none 0 (.d32 0xf0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 368) (ForAllInputs (DataStorePre (π.pc code 368) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x108)) s ((π.pc code 368) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 368) 14 (.sib 4 none 0 (.d32 0x108))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.letOp (n := 61) (.out (π.pc code 369) (movR64R64Effect (π.pc code 369) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 8] []) (.reg (.gpr 14))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 369) (fun s => s.RIP = (π.pc code 369)) (movR64R64Effect (π.pc code 369) 14 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 63) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (fun _ => nopEffect (π.pc code 370) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 46, RegMap.args [(3, 56), (4, 4), (5, 5), (6, 6), (8, 8), (9, 58), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 355) (movR32M32Effect (π.pc code 355) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 355) (ForAllInputs (DataLoadPre (π.pc code 355) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 355) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 355) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 356) (movR32M32Effect (π.pc code 356) 2 (.base 15 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 356) (ForAllInputs (DataLoadPre (π.pc code 356) (fun s => AddrMode.addr (.base 15 (.d8 0xc)) s ((π.pc code 356) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 356) 2 (.base 15 (.d8 0xc))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 357) (xorR32R32Effect (π.pc code 357) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (xorR32R32Effect (π.pc code 357) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 358) (ForAllInputs (DataStorePre (π.pc code 358) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 358) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 358) 8 (.sib 4 none 0 (.d8 0x48)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.out (π.pc code 359) (movR64M64Effect (π.pc code 359) 3 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 359) (ForAllInputs (DataLoadPre (π.pc code 359) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 359) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 359) 3 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 360) (movR32R32Effect (π.pc code 360) 3 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 360) (fun s => s.RIP = (π.pc code 360)) (movR32R32Effect (π.pc code 360) 3 0 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 66) (.out (π.pc code 361) (shrR32Effect (π.pc code 361) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 361) (fun s => s.RIP = (π.pc code 361)) (shrR32Effect (π.pc code 361) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 362) (ForAllInputs (DataStorePre (π.pc code 362) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 362) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 362) 0 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[66, 4]
    (.letOp (n := 69) (.out (π.pc code 363) (testR32R32Effect (π.pc code 363) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 70) (.out (π.pc code 363) (testR32R32Effect (π.pc code 363) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[57, 57]
    (.letOp (n := 71) (.out (π.pc code 363) (testR32R32Effect (π.pc code 363) 2 2 2) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 2] []) (.flag .OF)) #v[57, 57]
    (.letOp (n := 72) (.exec (π.pc code 363) (fun s => s.RIP = (π.pc code 363)) (testR32R32Effect (π.pc code 363) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[57, 57]
    (.letOp (n := 73) (.pure (condOp 14)) #v[69, 70, 71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 99, RegMap.args [(0, 66), (1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 45, RegMap.args [(0, 66), (1, 1), (2, 57), (3, 62), (4, 4), (5, 5), (6, 6), (8, 59), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 351) (movR64M64Effect (π.pc code 351) 6 (.base 15 (.d32 0xe0))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 351) (ForAllInputs (DataLoadPre (π.pc code 351) (fun s => AddrMode.addr (.base 15 (.d32 0xe0)) s ((π.pc code 351) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 351) 6 (.base 15 (.d32 0xe0))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 352) (movR64R64Effect (π.pc code 352) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 352) (fun s => s.RIP = (π.pc code 352)) (movR64R64Effect (π.pc code 352) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 353) (movR64R64Effect (π.pc code 353) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (movR64R64Effect (π.pc code 353) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 354) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 355)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 354) (ForAllInputs (DataPushPre (π.pc code 354))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 355)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 355⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 44, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 342) (movR64M64Effect (π.pc code 342) 7 (.sib 4 none 0 (.d32 0xe8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 342) (ForAllInputs (DataLoadPre (π.pc code 342) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s ((π.pc code 342) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 342) 7 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 343) (cdqeEffect (π.pc code 343) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 343) (fun s => s.RIP = (π.pc code 343)) (cdqeEffect (π.pc code 343) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 344) (ForAllInputs (DataStorePre (π.pc code 344) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x80)) s ((π.pc code 344) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 344) 0 (.sib 4 none 0 (.d32 0x80))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 60) (.out (π.pc code 345) (addR64R64Effect (π.pc code 345) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 61) (.exec (π.pc code 345) (fun s => s.RIP = (π.pc code 345)) (addR64R64Effect (π.pc code 345) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 62) (.out (π.pc code 346) (shlR64Effect (π.pc code 346) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 346) (fun s => s.RIP = (π.pc code 346)) (shlR64Effect (π.pc code 346) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[60]
    (.letOp (n := 64) (.out (π.pc code 347) (addR64R64Effect (π.pc code 347) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 62]
    (.letOp (n := 65) (.exec (π.pc code 347) (fun s => s.RIP = (π.pc code 347)) (addR64R64Effect (π.pc code 347) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 62]
    (.letOp (n := 66) (.out (π.pc code 348) (addR64M64Effect (π.pc code 348) 0 (.base 15 (.d32 0xf8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[62, 15]
    (.letOp (n := 67) (.exec (π.pc code 348) (ForAllInputs (DataLoadPre (π.pc code 348) (fun s => AddrMode.addr (.base 15 (.d32 0xf8)) s ((π.pc code 348) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 348) 0 (.base 15 (.d32 0xf8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[62, 15]
    (.letOp (n := 68) (.out (π.pc code 349) (movR64R64Effect (π.pc code 349) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 349) (fun s => s.RIP = (π.pc code 349)) (movR64R64Effect (π.pc code 349) 7 0) (Reg.operands [.gpr 0] [])) #v[66]
    (.letOp (n := 70) (.out (π.pc code 350) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 351)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 350) (ForAllInputs (DataPushPre (π.pc code 350))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 351)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 351⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 66), (1, 1), (2, 2), (3, 64), (4, 70), (5, 5), (6, 6), (7, 68), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 43, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 332) (movR64M64Effect (π.pc code 332) 15 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 332) (ForAllInputs (DataLoadPre (π.pc code 332) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 332) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 332) 15 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 333) (movR32M32LowEffect (π.pc code 333) 0 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 333) (ForAllInputs (DataLoadPre (π.pc code 333) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 333) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 333) 0 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 334) (movR64R64Effect (π.pc code 334) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (movR64R64Effect (π.pc code 334) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.exec (π.pc code 335) (ForAllInputs (DataStorePre (π.pc code 335) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 335) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 335) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 62) (.out (π.pc code 336) (movR32M32LowEffect (π.pc code 336) 7 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 336) (ForAllInputs (DataLoadPre (π.pc code 336) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 336) + BitVec.ofNat 64 7)) 4)) (movR32M32LowEffect (π.pc code 336) 7 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 337) (movR64M64Effect (π.pc code 337) 13 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 337) (ForAllInputs (DataLoadPre (π.pc code 337) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 337) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 337) 13 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 338) (imulR32M32Effect (π.pc code 338) 5 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 67) (.exec (π.pc code 338) (ForAllInputs (DataLoadPre (π.pc code 338) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 338) + BitVec.ofNat 64 5)) 4)) (imulR32M32Effect (π.pc code 338) 5 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 55]
    (.letOp (n := 68) (.out (π.pc code 339) (movR64M64Effect (π.pc code 339) 3 (.base 15 (.d32 0x100))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 15] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 69) (.exec (π.pc code 339) (ForAllInputs (DataLoadPre (π.pc code 339) (fun s => AddrMode.addr (.base 15 (.d32 0x100)) s ((π.pc code 339) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 339) 3 (.base 15 (.d32 0x100))) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 70) (.out (π.pc code 340) (movR64R64Effect (π.pc code 340) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[64]
    (.letOp (n := 71) (.exec (π.pc code 340) (fun s => s.RIP = (π.pc code 340)) (movR64R64Effect (π.pc code 340) 2 13) (Reg.operands [.gpr 13] [])) #v[64]
    (.letOp (n := 72) (.out (π.pc code 341) (imulR32R32Effect (π.pc code 341) 3 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[66, 62]
    (.letOp (n := 73) (.exec (π.pc code 341) (fun s => s.RIP = (π.pc code 341)) (imulR32R32Effect (π.pc code 341) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[66, 62]
    (.terminate (.br ⟨.local 42, RegMap.args [(0, 72), (1, 1), (2, 70), (3, 68), (4, 4), (5, 5), (6, 59), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 64), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 330) (movR64M64Effect (π.pc code 330) 14 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 330) (ForAllInputs (DataLoadPre (π.pc code 330) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 330) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 330) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 331) (movR32R32Effect (π.pc code 331) 3 9 3) (EffectPart.reads (.reg (.gpr 9)) [.gpr 3] []) (.reg (.gpr 9))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (movR32R32Effect (π.pc code 331) 3 9 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 41, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (14, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 327) (addR64Imm8Effect (π.pc code 327) 13 0x2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 327) (fun s => s.RIP = (π.pc code 327)) (addR64Imm8Effect (π.pc code 327) 13 0x2) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 328) (cmpR32R32Effect (π.pc code 328) 3 12 13) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 13] []) (.flag .ZF)) #v[12, 55]
    (.letOp (n := 58) (.out (π.pc code 328) (cmpR32R32Effect (π.pc code 328) 3 12 13) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 13] []) (.flag .SF)) #v[12, 55]
    (.letOp (n := 59) (.out (π.pc code 328) (cmpR32R32Effect (π.pc code 328) 3 12 13) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 13] []) (.flag .OF)) #v[12, 55]
    (.letOp (n := 60) (.exec (π.pc code 328) (fun s => s.RIP = (π.pc code 328)) (cmpR32R32Effect (π.pc code 328) 3 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[12, 55]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 33, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 40, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 315) (ForAllInputs (DataStorePre (π.pc code 315) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 315) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 315) 5 1 (.sib 14 (some 13) 2 .none)) (Reg.operands [.xmm 1, .gpr 14, .gpr 13] [])) #v[24, 14, 13]
    (.letOp (n := 56) (.out (π.pc code 316) (movssXmmM32Effect (π.pc code 316) 7 0 (.sib 5 (some 13) 2 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 5, .gpr 13] []) (.reg (.xmm 0))) #v[5, 13]
    (.letOp (n := 57) (.exec (π.pc code 316) (ForAllInputs (DataLoadPre (π.pc code 316) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x0)) s ((π.pc code 316) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 316) 7 0 (.sib 5 (some 13) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 13] [])) #v[5, 13]
    (.letOp (n := 58) (.out (π.pc code 317) (movssXmmM32Effect (π.pc code 317) 7 6 (.sib 5 (some 13) 2 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 6)) [.gpr 5, .gpr 13] []) (.reg (.xmm 6))) #v[5, 13]
    (.letOp (n := 59) (.exec (π.pc code 317) (ForAllInputs (DataLoadPre (π.pc code 317) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x4)) s ((π.pc code 317) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 317) 7 6 (.sib 5 (some 13) 2 (.d8 0x4))) (Reg.operands [.gpr 5, .gpr 13] [])) #v[5, 13]
    (.letOp (n := 60) (.out (π.pc code 318) (movapsXmmXmmEffect (π.pc code 318) 3 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 5] []) (.reg (.xmm 1))) #v[28]
    (.letOp (n := 61) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (movapsXmmXmmEffect (π.pc code 318) 3 1 5) (Reg.operands [.xmm 5] [])) #v[28]
    (.letOp (n := 62) (.out (π.pc code 319) (mulssXmmXmmEffect (π.pc code 319) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 56, 39]
    (.letOp (n := 63) (.out (π.pc code 319) (mulssXmmXmmEffect (π.pc code 319) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 56, 39]
    (.letOp (n := 64) (.exec (π.pc code 319) (FpMasked (fun s => s.RIP = (π.pc code 319))) (mulssXmmXmmEffect (π.pc code 319) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 56, 39]
    (.letOp (n := 65) (.out (π.pc code 320) (mulssXmmXmmEffect (π.pc code 320) 4 7 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[30, 58, 62]
    (.letOp (n := 66) (.out (π.pc code 320) (mulssXmmXmmEffect (π.pc code 320) 4 7 6) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 6, .mxcsr] []) (.reg (.xmm 7))) #v[30, 58, 62]
    (.letOp (n := 67) (.exec (π.pc code 320) (FpMasked (fun s => s.RIP = (π.pc code 320))) (mulssXmmXmmEffect (π.pc code 320) 4 7 6) (Reg.operands [.xmm 7, .xmm 6, .mxcsr] [])) #v[30, 58, 62]
    (.letOp (n := 68) (.out (π.pc code 321) (mulssXmmXmmEffect (π.pc code 321) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[56, 27, 65]
    (.letOp (n := 69) (.out (π.pc code 321) (mulssXmmXmmEffect (π.pc code 321) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[56, 27, 65]
    (.letOp (n := 70) (.exec (π.pc code 321) (FpMasked (fun s => s.RIP = (π.pc code 321))) (mulssXmmXmmEffect (π.pc code 321) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[56, 27, 65]
    (.letOp (n := 71) (.out (π.pc code 322) (mulssXmmXmmEffect (π.pc code 322) 4 6 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 6, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[58, 28, 68]
    (.letOp (n := 72) (.out (π.pc code 322) (mulssXmmXmmEffect (π.pc code 322) 4 6 5) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 5, .mxcsr] []) (.reg (.xmm 6))) #v[58, 28, 68]
    (.letOp (n := 73) (.exec (π.pc code 322) (FpMasked (fun s => s.RIP = (π.pc code 322))) (mulssXmmXmmEffect (π.pc code 322) 4 6 5) (Reg.operands [.xmm 6, .xmm 5, .mxcsr] [])) #v[58, 28, 68]
    (.letOp (n := 74) (.out (π.pc code 323) (subssXmmXmmEffect (π.pc code 323) 4 1 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[63, 66, 71]
    (.letOp (n := 75) (.out (π.pc code 323) (subssXmmXmmEffect (π.pc code 323) 4 1 7) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.xmm 1))) #v[63, 66, 71]
    (.letOp (n := 76) (.exec (π.pc code 323) (FpMasked (fun s => s.RIP = (π.pc code 323))) (subssXmmXmmEffect (π.pc code 323) 4 1 7) (Reg.operands [.xmm 1, .xmm 7, .mxcsr] [])) #v[63, 66, 71]
    (.letOp (n := 77) (.out (π.pc code 324) (addssXmmXmmEffect (π.pc code 324) 4 0 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[69, 72, 74]
    (.letOp (n := 78) (.out (π.pc code 324) (addssXmmXmmEffect (π.pc code 324) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.xmm 0))) #v[69, 72, 74]
    (.letOp (n := 79) (.exec (π.pc code 324) (FpMasked (fun s => s.RIP = (π.pc code 324))) (addssXmmXmmEffect (π.pc code 324) 4 0 6) (Reg.operands [.xmm 0, .xmm 6, .mxcsr] [])) #v[69, 72, 74]
    (.letOp (n := 80) (.out (π.pc code 325) (unpcklpsXmmXmmEffect (π.pc code 325) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[75, 78]
    (.letOp (n := 81) (.exec (π.pc code 325) (fun s => s.RIP = (π.pc code 325)) (unpcklpsXmmXmmEffect (π.pc code 325) 3 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[75, 78]
    (.letOp (n := 82) (.exec (π.pc code 326) (ForAllInputs (DataStorePre (π.pc code 326) (fun s => AddrMode.addr (.sib 5 (some 13) 2 (.d8 0x0)) s ((π.pc code 326) + BitVec.ofNat 64 6)) 8)) (movlpsM64XmmEffect (π.pc code 326) 6 1 (.sib 5 (some 13) 2 (.d8 0x0))) (Reg.operands [.xmm 1, .gpr 5, .gpr 13] [])) #v[80, 5, 13]
    (.terminate (.br ⟨.local 39, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 78), (24, 80), (25, 25), (26, 26), (27, 27), (28, 28), (29, 72), (30, 66), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩)))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 303) (movssXmmM32Effect (π.pc code 303) 6 0 (.sib 14 (some 13) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 13] []) (.reg (.xmm 0))) #v[14, 13]
    (.letOp (n := 56) (.exec (π.pc code 303) (ForAllInputs (DataLoadPre (π.pc code 303) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 303) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 303) 6 0 (.sib 14 (some 13) 2 .none)) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.letOp (n := 57) (.out (π.pc code 304) (movssXmmM32Effect (π.pc code 304) 7 6 (.sib 14 (some 13) 2 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 6)) [.gpr 14, .gpr 13] []) (.reg (.xmm 6))) #v[14, 13]
    (.letOp (n := 58) (.exec (π.pc code 304) (ForAllInputs (DataLoadPre (π.pc code 304) (fun s => AddrMode.addr (.sib 14 (some 13) 2 (.d8 0x4)) s ((π.pc code 304) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 304) 7 6 (.sib 14 (some 13) 2 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.letOp (n := 59) (.out (π.pc code 305) (movapsXmmXmmEffect (π.pc code 305) 3 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 5] []) (.reg (.xmm 1))) #v[28]
    (.letOp (n := 60) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (movapsXmmXmmEffect (π.pc code 305) 3 1 5) (Reg.operands [.xmm 5] [])) #v[28]
    (.letOp (n := 61) (.out (π.pc code 306) (movapsXmmXmmEffect (π.pc code 306) 3 7 4) (EffectPart.reads (.reg (.xmm 7)) [.xmm 4] []) (.reg (.xmm 7))) #v[27]
    (.letOp (n := 62) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (movapsXmmXmmEffect (π.pc code 306) 3 7 4) (Reg.operands [.xmm 4] [])) #v[27]
    (.letOp (n := 63) (.out (π.pc code 307) (mulssXmmXmmEffect (π.pc code 307) 4 7 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 307) (mulssXmmXmmEffect (π.pc code 307) 4 7 6) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 6, .mxcsr] []) (.reg (.xmm 7))) #v[61, 57, 39]
    (.letOp (n := 65) (.exec (π.pc code 307) (FpMasked (fun s => s.RIP = (π.pc code 307))) (mulssXmmXmmEffect (π.pc code 307) 4 7 6) (Reg.operands [.xmm 7, .xmm 6, .mxcsr] [])) #v[61, 57, 39]
    (.letOp (n := 66) (.out (π.pc code 308) (mulssXmmXmmEffect (π.pc code 308) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 55, 63]
    (.letOp (n := 67) (.out (π.pc code 308) (mulssXmmXmmEffect (π.pc code 308) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[59, 55, 63]
    (.letOp (n := 68) (.exec (π.pc code 308) (FpMasked (fun s => s.RIP = (π.pc code 308))) (mulssXmmXmmEffect (π.pc code 308) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[59, 55, 63]
    (.letOp (n := 69) (.out (π.pc code 309) (mulssXmmXmmEffect (π.pc code 309) 4 6 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 6, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[57, 28, 66]
    (.letOp (n := 70) (.out (π.pc code 309) (mulssXmmXmmEffect (π.pc code 309) 4 6 5) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 5, .mxcsr] []) (.reg (.xmm 6))) #v[57, 28, 66]
    (.letOp (n := 71) (.exec (π.pc code 309) (FpMasked (fun s => s.RIP = (π.pc code 309))) (mulssXmmXmmEffect (π.pc code 309) 4 6 5) (Reg.operands [.xmm 6, .xmm 5, .mxcsr] [])) #v[57, 28, 66]
    (.letOp (n := 72) (.out (π.pc code 310) (mulssXmmXmmEffect (π.pc code 310) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[55, 27, 69]
    (.letOp (n := 73) (.out (π.pc code 310) (mulssXmmXmmEffect (π.pc code 310) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[55, 27, 69]
    (.letOp (n := 74) (.exec (π.pc code 310) (FpMasked (fun s => s.RIP = (π.pc code 310))) (mulssXmmXmmEffect (π.pc code 310) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[55, 27, 69]
    (.letOp (n := 75) (.out (π.pc code 311) (subssXmmXmmEffect (π.pc code 311) 4 1 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[67, 64, 72]
    (.letOp (n := 76) (.out (π.pc code 311) (subssXmmXmmEffect (π.pc code 311) 4 1 7) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.xmm 1))) #v[67, 64, 72]
    (.letOp (n := 77) (.exec (π.pc code 311) (FpMasked (fun s => s.RIP = (π.pc code 311))) (subssXmmXmmEffect (π.pc code 311) 4 1 7) (Reg.operands [.xmm 1, .xmm 7, .mxcsr] [])) #v[67, 64, 72]
    (.letOp (n := 78) (.out (π.pc code 312) (movapsXmmXmmEffect (π.pc code 312) 3 7 4) (EffectPart.reads (.reg (.xmm 7)) [.xmm 4] []) (.reg (.xmm 7))) #v[27]
    (.letOp (n := 79) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (movapsXmmXmmEffect (π.pc code 312) 3 7 4) (Reg.operands [.xmm 4] [])) #v[27]
    (.letOp (n := 80) (.out (π.pc code 313) (addssXmmXmmEffect (π.pc code 313) 4 0 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[73, 70, 75]
    (.letOp (n := 81) (.out (π.pc code 313) (addssXmmXmmEffect (π.pc code 313) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.xmm 0))) #v[73, 70, 75]
    (.letOp (n := 82) (.exec (π.pc code 313) (FpMasked (fun s => s.RIP = (π.pc code 313))) (addssXmmXmmEffect (π.pc code 313) 4 0 6) (Reg.operands [.xmm 0, .xmm 6, .mxcsr] [])) #v[73, 70, 75]
    (.letOp (n := 83) (.out (π.pc code 314) (unpcklpsXmmXmmEffect (π.pc code 314) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0] []) (.reg (.xmm 1))) #v[76, 81]
    (.letOp (n := 84) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (unpcklpsXmmXmmEffect (π.pc code 314) 3 1 0) (Reg.operands [.xmm 1, .xmm 0] [])) #v[76, 81]
    (.terminate (.br ⟨.local 38, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 83), (25, 25), (26, 26), (27, 27), (28, 28), (29, 70), (30, 78), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 290) (movssXmmM32Effect (π.pc code 290) 6 6 (.sib 14 (some 13) 2 .none)) (EffectPart.reads (.reg (.xmm 6)) [.gpr 14, .gpr 13] []) (.reg (.xmm 6))) #v[14, 13]
    (.letOp (n := 56) (.exec (π.pc code 290) (ForAllInputs (DataLoadPre (π.pc code 290) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 290) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 290) 6 6 (.sib 14 (some 13) 2 .none)) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.letOp (n := 57) (.out (π.pc code 291) (movssXmmM32Effect (π.pc code 291) 7 1 (.sib 14 (some 13) 2 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 13] []) (.reg (.xmm 1))) #v[14, 13]
    (.letOp (n := 58) (.exec (π.pc code 291) (ForAllInputs (DataLoadPre (π.pc code 291) (fun s => AddrMode.addr (.sib 14 (some 13) 2 (.d8 0x4)) s ((π.pc code 291) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 291) 7 1 (.sib 14 (some 13) 2 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.letOp (n := 59) (.out (π.pc code 292) (movapsXmmXmmEffect (π.pc code 292) 3 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 5] []) (.reg (.xmm 0))) #v[28]
    (.letOp (n := 60) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (movapsXmmXmmEffect (π.pc code 292) 3 0 5) (Reg.operands [.xmm 5] [])) #v[28]
    (.letOp (n := 61) (.out (π.pc code 293) (movapsXmmXmmEffect (π.pc code 293) 3 7 4) (EffectPart.reads (.reg (.xmm 7)) [.xmm 4] []) (.reg (.xmm 7))) #v[27]
    (.letOp (n := 62) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (movapsXmmXmmEffect (π.pc code 293) 3 7 4) (Reg.operands [.xmm 4] [])) #v[27]
    (.letOp (n := 63) (.out (π.pc code 294) (mulssXmmXmmEffect (π.pc code 294) 4 0 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[59, 55, 39]
    (.letOp (n := 64) (.out (π.pc code 294) (mulssXmmXmmEffect (π.pc code 294) 4 0 6) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 6, .mxcsr] []) (.reg (.xmm 0))) #v[59, 55, 39]
    (.letOp (n := 65) (.exec (π.pc code 294) (FpMasked (fun s => s.RIP = (π.pc code 294))) (mulssXmmXmmEffect (π.pc code 294) 4 0 6) (Reg.operands [.xmm 0, .xmm 6, .mxcsr] [])) #v[59, 55, 39]
    (.letOp (n := 66) (.out (π.pc code 295) (mulssXmmXmmEffect (π.pc code 295) 4 7 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 63]
    (.letOp (n := 67) (.out (π.pc code 295) (mulssXmmXmmEffect (π.pc code 295) 4 7 1) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 1, .mxcsr] []) (.reg (.xmm 7))) #v[61, 57, 63]
    (.letOp (n := 68) (.exec (π.pc code 295) (FpMasked (fun s => s.RIP = (π.pc code 295))) (mulssXmmXmmEffect (π.pc code 295) 4 7 1) (Reg.operands [.xmm 7, .xmm 1, .mxcsr] [])) #v[61, 57, 63]
    (.letOp (n := 69) (.out (π.pc code 296) (mulssXmmXmmEffect (π.pc code 296) 4 4 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[27, 55, 66]
    (.letOp (n := 70) (.out (π.pc code 296) (mulssXmmXmmEffect (π.pc code 296) 4 4 6) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 6, .mxcsr] []) (.reg (.xmm 4))) #v[27, 55, 66]
    (.letOp (n := 71) (.exec (π.pc code 296) (FpMasked (fun s => s.RIP = (π.pc code 296))) (mulssXmmXmmEffect (π.pc code 296) 4 4 6) (Reg.operands [.xmm 4, .xmm 6, .mxcsr] [])) #v[27, 55, 66]
    (.letOp (n := 72) (.out (π.pc code 297) (mulssXmmXmmEffect (π.pc code 297) 4 5 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 5, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[28, 57, 69]
    (.letOp (n := 73) (.out (π.pc code 297) (mulssXmmXmmEffect (π.pc code 297) 4 5 1) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 1, .mxcsr] []) (.reg (.xmm 5))) #v[28, 57, 69]
    (.letOp (n := 74) (.exec (π.pc code 297) (FpMasked (fun s => s.RIP = (π.pc code 297))) (mulssXmmXmmEffect (π.pc code 297) 4 5 1) (Reg.operands [.xmm 5, .xmm 1, .mxcsr] [])) #v[28, 57, 69]
    (.letOp (n := 75) (.out (π.pc code 298) (subssXmmXmmEffect (π.pc code 298) 4 0 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[64, 67, 72]
    (.letOp (n := 76) (.out (π.pc code 298) (subssXmmXmmEffect (π.pc code 298) 4 0 7) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.xmm 0))) #v[64, 67, 72]
    (.letOp (n := 77) (.exec (π.pc code 298) (FpMasked (fun s => s.RIP = (π.pc code 298))) (subssXmmXmmEffect (π.pc code 298) 4 0 7) (Reg.operands [.xmm 0, .xmm 7, .mxcsr] [])) #v[64, 67, 72]
    (.letOp (n := 78) (.out (π.pc code 299) (addssXmmXmmEffect (π.pc code 299) 4 4 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[70, 73, 75]
    (.letOp (n := 79) (.out (π.pc code 299) (addssXmmXmmEffect (π.pc code 299) 4 4 5) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 5, .mxcsr] []) (.reg (.xmm 4))) #v[70, 73, 75]
    (.letOp (n := 80) (.exec (π.pc code 299) (FpMasked (fun s => s.RIP = (π.pc code 299))) (addssXmmXmmEffect (π.pc code 299) 4 4 5) (Reg.operands [.xmm 4, .xmm 5, .mxcsr] [])) #v[70, 73, 75]
    (.letOp (n := 81) (.out (π.pc code 300) (unpcklpsXmmXmmEffect (π.pc code 300) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4] []) (.reg (.xmm 0))) #v[76, 79]
    (.letOp (n := 82) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (unpcklpsXmmXmmEffect (π.pc code 300) 3 0 4) (Reg.operands [.xmm 0, .xmm 4] [])) #v[76, 79]
    (.letOp (n := 83) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.sib 14 (some 13) 2 .none) s ((π.pc code 301) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 301) 5 0 (.sib 14 (some 13) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 13] [])) #v[81, 14, 13]
    (.terminate (.br ⟨.local 39, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 81), (24, 57), (25, 25), (26, 26), (27, 79), (28, 73), (29, 55), (30, 67), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 286) (movssXmmM32Effect (π.pc code 286) 9 5 (.sib 4 none 0 (.d32 0x128))) (EffectPart.reads (.reg (.xmm 5)) [.gpr 4] []) (.reg (.xmm 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 286) (ForAllInputs (DataLoadPre (π.pc code 286) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x128)) s ((π.pc code 286) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 286) 9 5 (.sib 4 none 0 (.d32 0x128))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 287) (movssXmmM32Effect (π.pc code 287) 9 4 (.sib 4 none 0 (.d32 0x12c))) (EffectPart.reads (.reg (.xmm 4)) [.gpr 4] []) (.reg (.xmm 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 287) (ForAllInputs (DataLoadPre (π.pc code 287) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x12c)) s ((π.pc code 287) + BitVec.ofNat 64 9)) 4)) (movssXmmM32Effect (π.pc code 287) 9 4 (.sib 4 none 0 (.d32 0x12c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 288) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 4] []) (.flag .ZF)) #v[13, 4]
    (.letOp (n := 60) (.out (π.pc code 288) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 4] []) (.flag .SF)) #v[13, 4]
    (.letOp (n := 61) (.out (π.pc code 288) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 4] []) (.flag .OF)) #v[13, 4]
    (.letOp (n := 62) (.exec (π.pc code 288) (ForAllInputs (DataLoadPre (π.pc code 288) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 288) + BitVec.ofNat 64 8)) 4)) (cmpMREffect (π.pc code 288) 8 32 13 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 37, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 36, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (25, 25), (26, 26), (27, 57), (28, 55), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 279) (movR64R64Effect (π.pc code 279) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (movR64R64Effect (π.pc code 279) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 280) (leaR64Effect (π.pc code 280) 7 (.sib 4 none 0 (.d32 0x12c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (leaR64Effect (π.pc code 280) 7 (.sib 4 none 0 (.d32 0x12c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 281) (movapsXmmXmmEffect (π.pc code 281) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 60) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (movapsXmmXmmEffect (π.pc code 281) 3 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 61) (.out (π.pc code 282) (movssXmmM32Effect (π.pc code 282) 6 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 282) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 282) 6 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 283) (divssXmmXmmEffect (π.pc code 283) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 59, 39]
    (.letOp (n := 64) (.out (π.pc code 283) (divssXmmXmmEffect (π.pc code 283) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[61, 59, 39]
    (.letOp (n := 65) (.exec (π.pc code 283) (FpMasked (fun s => s.RIP = (π.pc code 283))) (divssXmmXmmEffect (π.pc code 283) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[61, 59, 39]
    (.letOp (n := 66) (.out (π.pc code 284) (mulssXmmM32Effect (π.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[64, 63, 4]
    (.letOp (n := 67) (.out (π.pc code 284) (mulssXmmM32Effect (π.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[64, 63, 4]
    (.letOp (n := 68) (.exec (π.pc code 284) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 284) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 284) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 284) 6 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[64, 63, 4]
    (.letOp (n := 69) (.out (π.pc code 285) (callEffect (fun _ => (π.sym "sincosf")) (π.pc code 286)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 285) (ForAllInputs (DataPushPre (π.pc code 285))) (callEffect (fun _ => (π.sym "sincosf")) (π.pc code 286)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 286⟩) #v[]
    (.terminate (.call ⟨.fn "sincosf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 66), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 35, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 271) (movR32R32Effect (π.pc code 271) 3 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (movR32R32Effect (π.pc code 271) 3 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 272) (movssXmmM32Effect (π.pc code 272) 8 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 272) (ForAllInputs (DataLoadPre (π.pc code 272) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 272) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 272) 8 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 273) (pxorXmmXmmEffect (π.pc code 273) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (pxorXmmXmmEffect (π.pc code 273) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 274) (cdqEffect (π.pc code 274) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (cdqEffect (π.pc code 274) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 275) (idivR32Effect (π.pc code 275) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[3, 61, 55]
    (.letOp (n := 64) (.out (π.pc code 275) (idivR32Effect (π.pc code 275) 2 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[3, 61, 55]
    (.letOp (n := 65) (.exec (π.pc code 275) (DivPre (fun s => s.RIP = (π.pc code 275)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 3 : Operand 32).read s))) (idivR32Effect (π.pc code 275) 2 3) (Reg.operands [.gpr 3, .gpr 2, .gpr 0] [])) #v[3, 61, 55]
    (.letOp (n := 66) (.out (π.pc code 276) (cvtsi2ssXmmR32Effect (π.pc code 276) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 2, .mxcsr] []) (.reg (.mxcsr))) #v[59, 63, 39]
    (.letOp (n := 67) (.out (π.pc code 276) (cvtsi2ssXmmR32Effect (π.pc code 276) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 2, .mxcsr] []) (.reg (.xmm 1))) #v[59, 63, 39]
    (.letOp (n := 68) (.exec (π.pc code 276) (FpMasked (fun s => s.RIP = (π.pc code 276))) (cvtsi2ssXmmR32Effect (π.pc code 276) 4 1 2) (Reg.operands [.xmm 1, .gpr 2, .mxcsr] [])) #v[59, 63, 39]
    (.letOp (n := 69) (.out (π.pc code 277) (divssXmmM32Effect (π.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[67, 66, 4]
    (.letOp (n := 70) (.out (π.pc code 277) (divssXmmM32Effect (π.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.xmm 1))) #v[67, 66, 4]
    (.letOp (n := 71) (.exec (π.pc code 277) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 277) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 277) + BitVec.ofNat 64 6)) 4))) (divssXmmM32Effect (π.pc code 277) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .mxcsr, .gpr 4] [])) #v[67, 66, 4]
    (.letOp (n := 72) (.out (π.pc code 278) (callEffect (fun _ => (π.sym "powf")) (π.pc code 279)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 278) (ForAllInputs (DataPushPre (π.pc code 278))) (callEffect (fun _ => (π.sym "powf")) (π.pc code 279)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.const ⟨64, π.pc code 279⟩) #v[]
    (.terminate (.call ⟨.fn "powf", RegMap.args [(0, 64), (1, 1), (2, 63), (3, 3), (4, 72), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ { target := .local 34, kept := #v[], arity := rfl, guard := some (Fin.last 74) })))))))))))))))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 257) (pxorXmmXmmEffect (π.pc code 257) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[27, 27]
    (.letOp (n := 56) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (pxorXmmXmmEffect (π.pc code 257) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[27, 27]
    (.letOp (n := 57) (.out (π.pc code 258) (movssXmmM32Effect (π.pc code 258) 8 2 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 258) (ForAllInputs (DataLoadPre (π.pc code 258) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 258) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 258) 8 2 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 259) (ForAllInputs (DataStorePre (π.pc code 259) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 259) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 259) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.letOp (n := 60) (.out (π.pc code 260) (xorR32R32Effect (π.pc code 260) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (xorR32R32Effect (π.pc code 260) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 261) (cvtsi2ssXmmR32Effect (π.pc code 261) 5 4 9) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .gpr 9, .mxcsr] []) (.reg (.mxcsr))) #v[55, 9, 39]
    (.letOp (n := 63) (.out (π.pc code 261) (cvtsi2ssXmmR32Effect (π.pc code 261) 5 4 9) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .gpr 9, .mxcsr] []) (.reg (.xmm 4))) #v[55, 9, 39]
    (.letOp (n := 64) (.exec (π.pc code 261) (FpMasked (fun s => s.RIP = (π.pc code 261))) (cvtsi2ssXmmR32Effect (π.pc code 261) 5 4 9) (Reg.operands [.xmm 4, .gpr 9, .mxcsr] [])) #v[55, 9, 39]
    (.letOp (n := 65) (.out (π.pc code 262) (movR64R64Effect (π.pc code 262) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 3] []) (.reg (.gpr 14))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64R64Effect (π.pc code 262) 14 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 67) (.out (π.pc code 263) (leaR64Effect (π.pc code 263) 15 (.sib 4 none 0 (.d32 0x128))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (leaR64Effect (π.pc code 263) 15 (.sib 4 none 0 (.d32 0x128))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 264) (movR32R32Effect (π.pc code 264) 3 3 9) (EffectPart.reads (.reg (.gpr 3)) [.gpr 9] []) (.reg (.gpr 3))) #v[9]
    (.letOp (n := 70) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (movR32R32Effect (π.pc code 264) 3 3 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 71) (.exec (π.pc code 265) (ForAllInputs (DataStorePre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 265) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 265) 6 2 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 72) (.exec (π.pc code 266) (ForAllInputs (DataStorePre (π.pc code 266) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 266) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 266) 6 4 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 4, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 73) (.out (π.pc code 267) (pxorXmmXmmEffect (π.pc code 267) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[63, 63]
    (.letOp (n := 74) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (pxorXmmXmmEffect (π.pc code 267) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[63, 63]
    (.letOp (n := 75) (.out (π.pc code 268) (cvtsi2ssXmmM32Effect (π.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[73, 62, 4]
    (.letOp (n := 76) (.out (π.pc code 268) (cvtsi2ssXmmM32Effect (π.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .mxcsr, .gpr 4] []) (.reg (.xmm 4))) #v[73, 62, 4]
    (.letOp (n := 77) (.exec (π.pc code 268) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 268) + BitVec.ofNat 64 6)) 4))) (cvtsi2ssXmmM32Effect (π.pc code 268) 6 4 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.xmm 4, .mxcsr, .gpr 4] [])) #v[73, 62, 4]
    (.letOp (n := 78) (.exec (π.pc code 269) (ForAllInputs (DataStorePre (π.pc code 269) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 269) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 269) 6 4 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 4, .gpr 4] [])) #v[76, 4]
    (.letOp (n := 79) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (fun _ => nopEffect (π.pc code 270) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 33, RegMap.args [(1, 1), (3, 69), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 65), (15, 67), (22, 22), (24, 24), (25, 57), (26, 26), (27, 76), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 254) (testR32R32Effect (π.pc code 254) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.out (π.pc code 254) (testR32R32Effect (π.pc code 254) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 254) (testR32R32Effect (π.pc code 254) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (testR32R32Effect (π.pc code 254) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.out (π.pc code 255) (movR32M32Effect (π.pc code 255) 9 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 255) (ForAllInputs (DataLoadPre (π.pc code 255) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 255) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 255) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 41, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 32, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 59), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 247) (addR64M64Effect (π.pc code 247) 15 (.base 13 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 13] []) (.reg (.gpr 15))) #v[15, 13]
    (.letOp (n := 56) (.exec (π.pc code 247) (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.base 13 (.d8 0x50)) s ((π.pc code 247) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 247) 15 (.base 13 (.d8 0x50))) (Reg.operands [.gpr 15, .gpr 13] [])) #v[15, 13]
    (.letOp (n := 57) (.out (π.pc code 248) (movR64M64Effect (π.pc code 248) 6 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 248) (ForAllInputs (DataLoadPre (π.pc code 248) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 248) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 248) 6 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 249) (movR32R32Effect (π.pc code 249) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (movR32R32Effect (π.pc code 249) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 250) (movR64M64Effect (π.pc code 250) 7 (.base 13 (.d32 0xe0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 62) (.exec (π.pc code 250) (ForAllInputs (DataLoadPre (π.pc code 250) (fun s => AddrMode.addr (.base 13 (.d32 0xe0)) s ((π.pc code 250) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 250) 7 (.base 13 (.d32 0xe0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 63) (.out (π.pc code 251) (movR32M32Effect (π.pc code 251) 8 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 251) (ForAllInputs (DataLoadPre (π.pc code 251) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 251) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 251) 8 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 252) (movR64R64Effect (π.pc code 252) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 252) (fun s => s.RIP = (π.pc code 252)) (movR64R64Effect (π.pc code 252) 2 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 67) (.out (π.pc code 253) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 254)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 253) (ForAllInputs (DataPushPre (π.pc code 253))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 254)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 254⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 59), (2, 65), (3, 3), (4, 67), (5, 5), (6, 57), (7, 61), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 239) (movR64M64Effect (π.pc code 239) 5 (.base 13 (.d32 0xd8))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 13] []) (.reg (.gpr 5))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 239) (ForAllInputs (DataLoadPre (π.pc code 239) (fun s => AddrMode.addr (.base 13 (.d32 0xd8)) s ((π.pc code 239) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 239) 5 (.base 13 (.d32 0xd8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 240) (movR64M64Effect (π.pc code 240) 2 (.base 13 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 240) (ForAllInputs (DataLoadPre (π.pc code 240) (fun s => AddrMode.addr (.base 13 (.d8 0x48)) s ((π.pc code 240) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 240) 2 (.base 13 (.d8 0x48))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 241) (movR32R32Effect (π.pc code 241) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movR32R32Effect (π.pc code 241) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 242) (movR32M32Effect (π.pc code 242) 8 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 242) (ForAllInputs (DataLoadPre (π.pc code 242) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 242) + BitVec.ofNat 64 8)) 4)) (movR32M32Effect (π.pc code 242) 8 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 243) (movR64M64Effect (π.pc code 243) 6 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 243) (ForAllInputs (DataLoadPre (π.pc code 243) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 243) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 243) 6 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 244) (addR64R64Effect (π.pc code 244) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 15] []) (.reg (.gpr 2))) #v[57, 15]
    (.letOp (n := 66) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (addR64R64Effect (π.pc code 244) 2 15) (Reg.operands [.gpr 2, .gpr 15] [])) #v[57, 15]
    (.letOp (n := 67) (.out (π.pc code 245) (movR64R64Effect (π.pc code 245) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (movR64R64Effect (π.pc code 245) 7 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 69) (.out (π.pc code 246) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 247)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 246) (ForAllInputs (DataPushPre (π.pc code 246))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 247)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 247⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 59), (2, 65), (3, 3), (4, 69), (5, 55), (6, 63), (7, 67), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 226) (movR64M64Effect (π.pc code 226) 13 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 226) (ForAllInputs (DataLoadPre (π.pc code 226) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 226) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 226) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 227) (movR64R64Effect (π.pc code 227) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 227) (fun s => s.RIP = (π.pc code 227)) (movR64R64Effect (π.pc code 227) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 228) (movR32R32Effect (π.pc code 228) 3 8 12) (EffectPart.reads (.reg (.gpr 8)) [.gpr 12] []) (.reg (.gpr 8))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (movR32R32Effect (π.pc code 228) 3 8 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 229) (movR64M64Effect (π.pc code 229) 15 (.sib 4 none 0 (.d32 0xb0))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 229) (ForAllInputs (DataLoadPre (π.pc code 229) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 229) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 229) 15 (.sib 4 none 0 (.d32 0xb0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 230) (movR32R32Effect (π.pc code 230) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 64) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (movR32R32Effect (π.pc code 230) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 65) (.exec (π.pc code 231) (ForAllInputs (DataStorePre (π.pc code 231) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 231) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 231) 5 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 66) (.out (π.pc code 232) (movR64M64Effect (π.pc code 232) 3 (.base 13 (.d32 0xd0))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 13] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 232) (ForAllInputs (DataLoadPre (π.pc code 232) (fun s => AddrMode.addr (.base 13 (.d32 0xd0)) s ((π.pc code 232) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 232) 3 (.base 13 (.d32 0xd0))) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 68) (.out (π.pc code 233) (movR64M64Effect (π.pc code 233) 2 (.base 13 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 69) (.exec (π.pc code 233) (ForAllInputs (DataLoadPre (π.pc code 233) (fun s => AddrMode.addr (.base 13 (.d8 0x40)) s ((π.pc code 233) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 233) 2 (.base 13 (.d8 0x40))) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 70) (.out (π.pc code 234) (shlR64Effect (π.pc code 234) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[61]
    (.letOp (n := 71) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (shlR64Effect (π.pc code 234) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 72) (.out (π.pc code 235) (addR64R64Effect (π.pc code 235) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 15] []) (.reg (.gpr 2))) #v[68, 70]
    (.letOp (n := 73) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (addR64R64Effect (π.pc code 235) 2 15) (Reg.operands [.gpr 2, .gpr 15] [])) #v[68, 70]
    (.letOp (n := 74) (.out (π.pc code 236) (movR64R64Effect (π.pc code 236) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 75) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (movR64R64Effect (π.pc code 236) 7 3) (Reg.operands [.gpr 3] [])) #v[66]
    (.letOp (n := 76) (.exec (π.pc code 237) (ForAllInputs (DataStorePre (π.pc code 237) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd0)) s ((π.pc code 237) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 237) 15 (.sib 4 none 0 (.d32 0xd0))) (Reg.operands [.gpr 15, .gpr 4] [])) #v[70, 4]
    (.letOp (n := 77) (.out (π.pc code 238) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 239)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 78) (.exec (π.pc code 238) (ForAllInputs (DataPushPre (π.pc code 238))) (callEffect (fun _ => (π.sym "matmul")) (π.pc code 239)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 79) (.const ⟨64, π.pc code 239⟩) #v[]
    (.terminate (.call ⟨.fn "matmul", RegMap.args [(0, 0), (1, 63), (2, 72), (3, 66), (4, 77), (5, 5), (6, 57), (7, 74), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 79) }))))))))))))))))))))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 220) (movR64M64Effect (π.pc code 220) 5 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 220) (ForAllInputs (DataLoadPre (π.pc code 220) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 220) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 220) 5 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 221) (movR64R64Effect (π.pc code 221) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR64R64Effect (π.pc code 221) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 222) (movR32R32Effect (π.pc code 222) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (movR32R32Effect (π.pc code 222) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 223) (ForAllInputs (DataStorePre (π.pc code 223) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 223) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 223) 9 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 62) (.out (π.pc code 224) (movR64R64Effect (π.pc code 224) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 224) (fun s => s.RIP = (π.pc code 224)) (movR64R64Effect (π.pc code 224) 7 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 225) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 226)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 225) (ForAllInputs (DataPushPre (π.pc code 225))) (callEffect (fun _ => (π.sym "quantize")) (π.pc code 226)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 226⟩) #v[]
    (.terminate (.call ⟨.fn "quantize", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 64), (5, 55), (6, 57), (7, 62), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 28, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 206) (leaR64Effect (π.pc code 206) 0 (.base 13 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (leaR64Effect (π.pc code 206) 0 (.base 13 (.d8 0x1))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 207) (ForAllInputs (DataStorePre (π.pc code 207) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 207) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 207) 5 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 58) (.out (π.pc code 208) (movR32M32Effect (π.pc code 208) 12 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 208) (ForAllInputs (DataLoadPre (π.pc code 208) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 208) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 208) 12 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 209) (ForAllInputs (DataStorePre (π.pc code 209) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 209) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 209) 0 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 61) (.out (π.pc code 210) (movR32M32LowEffect (π.pc code 210) 0 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 210) (ForAllInputs (DataLoadPre (π.pc code 210) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 210) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 210) 0 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 211) (ForAllInputs (DataStorePre (π.pc code 211) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc8)) s ((π.pc code 211) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 211) 10 (.sib 4 none 0 (.d32 0xc8))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 64) (.out (π.pc code 212) (shrR32Effect (π.pc code 212) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (shrR32Effect (π.pc code 212) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 213) (ForAllInputs (DataStorePre (π.pc code 213) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb8)) s ((π.pc code 213) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 213) 8 (.sib 4 none 0 (.d32 0xb8))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 67) (.out (π.pc code 214) (shlR64Effect (π.pc code 214) 4 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (shlR64Effect (π.pc code 214) 4 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[64]
    (.letOp (n := 69) (.exec (π.pc code 215) (ForAllInputs (DataStorePre (π.pc code 215) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x100)) s ((π.pc code 215) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 215) 13 (.sib 4 none 0 (.d32 0x100))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 70) (.exec (π.pc code 216) (ForAllInputs (DataStorePre (π.pc code 216) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa0)) s ((π.pc code 216) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 216) 0 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 71) (.exec (π.pc code 217) (ForAllInputs (DataStorePre (π.pc code 217) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc0)) s ((π.pc code 217) + BitVec.ofNat 64 8)) 4)) (movM32R32Effect (π.pc code 217) 9 (.sib 4 none 0 (.d32 0xc0))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 72) (.out (π.pc code 218) (movR32R32Effect (π.pc code 218) 3 9 11) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11] []) (.reg (.gpr 9))) #v[11]
    (.letOp (n := 73) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (movR32R32Effect (π.pc code 218) 3 9 11) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 74) (.exec (π.pc code 219) (ForAllInputs (DataStorePre (π.pc code 219) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xc4)) s ((π.pc code 219) + BitVec.ofNat 64 9)) 4)) (movssM32XmmEffect (π.pc code 219) 9 3 (.sib 4 none 0 (.d32 0xc4))) (Reg.operands [.xmm 3, .gpr 4] [])) #v[26, 4]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 67), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 72), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 202) (movsxdR64R32Effect (π.pc code 202) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (movsxdR64R32Effect (π.pc code 202) 3 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 203) (mulssXmmM32Effect (π.pc code 203) 6 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 14, .gpr 0] []) (.reg (.mxcsr))) #v[25, 39, 14, 55]
    (.letOp (n := 58) (.out (π.pc code 203) (mulssXmmM32Effect (π.pc code 203) 6 2 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 14, .gpr 0] []) (.reg (.xmm 2))) #v[25, 39, 14, 55]
    (.letOp (n := 59) (.exec (π.pc code 203) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 203) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 203) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 203) 6 2 (.sib 14 (some 0) 2 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 14, .gpr 0] [])) #v[25, 39, 14, 55]
    (.letOp (n := 60) (.out (π.pc code 204) (mulssXmmM32Effect (π.pc code 204) 5 2 (.sib 1 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 1, .gpr 0] []) (.reg (.mxcsr))) #v[58, 57, 1, 55]
    (.letOp (n := 61) (.out (π.pc code 204) (mulssXmmM32Effect (π.pc code 204) 5 2 (.sib 1 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 1, .gpr 0] []) (.reg (.xmm 2))) #v[58, 57, 1, 55]
    (.letOp (n := 62) (.exec (π.pc code 204) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 204) (fun s => AddrMode.addr (.sib 1 (some 0) 2 .none) s ((π.pc code 204) + BitVec.ofNat 64 5)) 4))) (mulssXmmM32Effect (π.pc code 204) 5 2 (.sib 1 (some 0) 2 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 1, .gpr 0] [])) #v[58, 57, 1, 55]
    (.letOp (n := 63) (.exec (π.pc code 205) (ForAllInputs (DataStorePre (π.pc code 205) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 205) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 205) 5 2 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 2, .gpr 3, .gpr 0] [])) #v[61, 3, 55]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 198) (movR32R32Effect (π.pc code 198) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (movR32R32Effect (π.pc code 198) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 199) (leaR64Effect (π.pc code 199) 1 (.sib 12 (some 10) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12, .gpr 10] []) (.reg (.gpr 1))) #v[12, 10]
    (.letOp (n := 58) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (leaR64Effect (π.pc code 199) 1 (.sib 12 (some 10) 0 .none)) (Reg.operands [.gpr 12, .gpr 10] [])) #v[12, 10]
    (.letOp (n := 59) (.out (π.pc code 200) (andR32Imm8Effect (π.pc code 200) 3 0 0xfe) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (andR32Imm8Effect (π.pc code 200) 3 0 0xfe) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 201) (addR32R32Effect (π.pc code 201) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 59]
    (.letOp (n := 62) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (addR32R32Effect (π.pc code 201) 2 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 59]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 59), (1, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 186) (movqXmmM64Effect (π.pc code 186) 6 1 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14, .gpr 0] []) (.reg (.xmm 1))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 186) (ForAllInputs (DataLoadPre (π.pc code 186) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 186) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 186) 6 1 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 187) (movapsXmmXmmEffect (π.pc code 187) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (movapsXmmXmmEffect (π.pc code 187) 3 0 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 188) (leaR64Effect (π.pc code 188) 2 (.sib 8 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8, .gpr 0] []) (.reg (.gpr 2))) #v[8, 0]
    (.letOp (n := 60) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (leaR64Effect (π.pc code 188) 2 (.sib 8 (some 0) 0 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 0]
    (.letOp (n := 61) (.out (π.pc code 189) (shufpsXmmXmmImm8Effect (π.pc code 189) 4 0 0 0xe0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (shufpsXmmXmmImm8Effect (π.pc code 189) 4 0 0 0xe0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 190) (movqXmmXmmEffect (π.pc code 190) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (movqXmmXmmEffect (π.pc code 190) 4 0 0) (Reg.operands [.xmm 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 191) (mulpsXmmXmmEffect (π.pc code 191) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 63, 39]
    (.letOp (n := 66) (.out (π.pc code 191) (mulpsXmmXmmEffect (π.pc code 191) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 63, 39]
    (.letOp (n := 67) (.exec (π.pc code 191) (FpMasked (fun s => s.RIP = (π.pc code 191))) (mulpsXmmXmmEffect (π.pc code 191) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 63, 39]
    (.letOp (n := 68) (.out (π.pc code 192) (movqXmmM64Effect (π.pc code 192) 6 0 (.sib 12 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 12, .gpr 2] []) (.reg (.xmm 0))) #v[12, 59]
    (.letOp (n := 69) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.sib 12 (some 2) 2 .none) s ((π.pc code 192) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 192) 6 0 (.sib 12 (some 2) 2 .none)) (Reg.operands [.gpr 12, .gpr 2] [])) #v[12, 59]
    (.letOp (n := 70) (.out (π.pc code 193) (movqXmmXmmEffect (π.pc code 193) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[66]
    (.letOp (n := 71) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (movqXmmXmmEffect (π.pc code 193) 4 1 1) (Reg.operands [.xmm 1] [])) #v[66]
    (.letOp (n := 72) (.out (π.pc code 194) (mulpsXmmXmmEffect (π.pc code 194) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[68, 70, 65]
    (.letOp (n := 73) (.out (π.pc code 194) (mulpsXmmXmmEffect (π.pc code 194) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[68, 70, 65]
    (.letOp (n := 74) (.exec (π.pc code 194) (FpMasked (fun s => s.RIP = (π.pc code 194))) (mulpsXmmXmmEffect (π.pc code 194) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[68, 70, 65]
    (.letOp (n := 75) (.exec (π.pc code 195) (ForAllInputs (DataStorePre (π.pc code 195) (fun s => AddrMode.addr (.sib 3 (some 0) 2 .none) s ((π.pc code 195) + BitVec.ofNat 64 4)) 8)) (movlpsM64XmmEffect (π.pc code 195) 4 0 (.sib 3 (some 0) 2 .none)) (Reg.operands [.xmm 0, .gpr 3, .gpr 0] [])) #v[73, 3, 0]
    (.letOp (n := 76) (.out (π.pc code 196) (testR8Imm8Effect (π.pc code 196) 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 77) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (testR8Imm8Effect (π.pc code 196) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 78) (.pure (condOp 4)) #v[76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 73), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 73), (24, 70), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 183) (subR32R32Effect (π.pc code 183) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 6] []) (.reg (.gpr 7))) #v[7, 6]
    (.letOp (n := 56) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (subR32R32Effect (π.pc code 183) 2 7 6) (Reg.operands [.gpr 7, .gpr 6] [])) #v[7, 6]
    (.letOp (n := 57) (.out (π.pc code 184) (cmpR32Imm8Effect (π.pc code 184) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (cmpR32Imm8Effect (π.pc code 184) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 177) (movR32M32LowEffect (π.pc code 177) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 177) (ForAllInputs (DataLoadPre (π.pc code 177) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 177) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 177) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 178) (movR32R32Effect (π.pc code 178) 2 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (movR32R32Effect (π.pc code 178) 2 6 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 179) (andR32Imm8Effect (π.pc code 179) 3 6 0xfc) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (andR32Imm8Effect (π.pc code 179) 3 6 0xfc) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 180) (movR32R32Effect (π.pc code 180) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (movR32R32Effect (π.pc code 180) 2 0 6) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 181) (cmpR32R32Effect (π.pc code 181) 2 6 7) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[59, 55]
    (.letOp (n := 64) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (cmpR32R32Effect (π.pc code 181) 2 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[59, 55]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 26, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 22, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (movupsXmmM128Effect (π.pc code 169) 5 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 169) (ForAllInputs (DataLoadPre (π.pc code 169) (fun s => AddrMode.addr (.sib 14 (some 0) 0 .none) s ((π.pc code 169) + BitVec.ofNat 64 5)) 16)) (movupsXmmM128Effect (π.pc code 169) 5 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 170) (movupsXmmM128Effect (π.pc code 170) 4 4 (.sib 1 (some 0) 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 1, .gpr 0] []) (.reg (.xmm 4))) #v[1, 0]
    (.letOp (n := 58) (.exec (π.pc code 170) (ForAllInputs (DataLoadPre (π.pc code 170) (fun s => AddrMode.addr (.sib 1 (some 0) 0 .none) s ((π.pc code 170) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 170) 4 4 (.sib 1 (some 0) 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 59) (.out (π.pc code 171) (mulpsXmmXmmEffect (π.pc code 171) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 171) (mulpsXmmXmmEffect (π.pc code 171) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 171) (FpMasked (fun s => s.RIP = (π.pc code 171))) (mulpsXmmXmmEffect (π.pc code 171) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 172) (mulpsXmmXmmEffect (π.pc code 172) 3 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 172) (mulpsXmmXmmEffect (π.pc code 172) 3 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 172) (FpMasked (fun s => s.RIP = (π.pc code 172))) (mulpsXmmXmmEffect (π.pc code 172) 3 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[60, 57, 59]
    (.letOp (n := 65) (.exec (π.pc code 173) (ForAllInputs (DataStorePre (π.pc code 173) (fun s => AddrMode.addr (.sib 3 (some 0) 0 .none) s ((π.pc code 173) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 173) 4 0 (.sib 3 (some 0) 0 .none)) (Reg.operands [.xmm 0, .gpr 3, .gpr 0] [])) #v[63, 3, 0]
    (.letOp (n := 66) (.out (π.pc code 174) (addR64Imm8Effect (π.pc code 174) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (addR64Imm8Effect (π.pc code 174) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.out (π.pc code 175) (cmpR64R64Effect (π.pc code 175) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[66, 2]
    (.letOp (n := 69) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (cmpR64R64Effect (π.pc code 175) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[66, 2]
    (.letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 20, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 21, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 57), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 162) (shrR32Effect (π.pc code 162) 3 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (shrR32Effect (π.pc code 162) 3 7 2) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 163) (movapsXmmXmmEffect (π.pc code 163) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (movapsXmmXmmEffect (π.pc code 163) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 164) (leaR64Effect (π.pc code 164) 1 (.sib 12 (some 10) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12, .gpr 10] []) (.reg (.gpr 1))) #v[12, 10]
    (.letOp (n := 60) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (leaR64Effect (π.pc code 164) 1 (.sib 12 (some 10) 0 .none)) (Reg.operands [.gpr 12, .gpr 10] [])) #v[12, 10]
    (.letOp (n := 61) (.out (π.pc code 165) (xorR32R32Effect (π.pc code 165) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (xorR32R32Effect (π.pc code 165) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 166) (movR32R32Effect (π.pc code 166) 2 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (movR32R32Effect (π.pc code 166) 2 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 167) (shufpsXmmXmmImm8Effect (π.pc code 167) 4 1 1 0x0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[57, 57]
    (.letOp (n := 66) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (shufpsXmmXmmImm8Effect (π.pc code 167) 4 1 1 0x0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[57, 57]
    (.letOp (n := 67) (.out (π.pc code 168) (shlR64Effect (π.pc code 168) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (shlR64Effect (π.pc code 168) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 61), (1, 59), (2, 67), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 65), (25, 25), (26, 26), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 4 9 0x2) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (cmpR32Imm8Effect (π.pc code 160) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 215, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 19, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (leaR64Effect (π.pc code 155) 2 (.base 14 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (leaR64Effect (π.pc code 155) 2 (.base 14 (.d8 0x4))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 156) (movR64R64Effect (π.pc code 156) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (movR64R64Effect (π.pc code 156) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 157) (subR64R64Effect (π.pc code 157) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (subR64R64Effect (π.pc code 157) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 158) (cmpR64Imm8Effect (π.pc code 158) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 158) (cmpR64Imm8Effect (π.pc code 158) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (cmpR64Imm8Effect (π.pc code 158) 0 0x8) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 184, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 18, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 150) (leaR64Effect (π.pc code 150) 2 (.sib 12 (some 10) 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12, .gpr 10] []) (.reg (.gpr 2))) #v[12, 10]
    (.letOp (n := 56) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (leaR64Effect (π.pc code 150) 2 (.sib 12 (some 10) 0 (.d8 0x4))) (Reg.operands [.gpr 12, .gpr 10] [])) #v[12, 10]
    (.letOp (n := 57) (.out (π.pc code 151) (movR64R64Effect (π.pc code 151) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (movR64R64Effect (π.pc code 151) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 152) (subR64R64Effect (π.pc code 152) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (subR64R64Effect (π.pc code 152) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 153) (cmpR64Imm8Effect (π.pc code 153) 0 0x8) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 153) (cmpR64Imm8Effect (π.pc code 153) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (cmpR64Imm8Effect (π.pc code 153) 0 0x8) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 184, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 17, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (movR32M32LowEffect (π.pc code 147) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 147) (ForAllInputs (DataLoadPre (π.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 147) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 147) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 148) (cmpR32Imm8Effect (π.pc code 148) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (cmpR32Imm8Effect (π.pc code 148) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 184, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 144) (sqrtssXmmXmmEffect (π.pc code 144) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 144) (sqrtssXmmXmmEffect (π.pc code 144) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 144) (FpMasked (fun s => s.RIP = (π.pc code 144))) (sqrtssXmmXmmEffect (π.pc code 144) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 145) (movssXmmM32Effect (π.pc code 145) 8 2 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 145) (ForAllInputs (DataLoadPre (π.pc code 145) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 145) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 145) 8 2 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 146) (divssXmmXmmEffect (π.pc code 146) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[58, 56, 55]
    (.letOp (n := 61) (.out (π.pc code 146) (divssXmmXmmEffect (π.pc code 146) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[58, 56, 55]
    (.letOp (n := 62) (.exec (π.pc code 146) (FpMasked (fun s => s.RIP = (π.pc code 146))) (divssXmmXmmEffect (π.pc code 146) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[58, 56, 55]
    (.terminate (.br ⟨.local 15, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (divssXmmXmmEffect (π.pc code 138) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[24, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 138) (divssXmmXmmEffect (π.pc code 138) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[24, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 138) (FpMasked (fun s => s.RIP = (π.pc code 138))) (divssXmmXmmEffect (π.pc code 138) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[24, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 139) (movssXmmM32Effect (π.pc code 139) 8 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 139) (ForAllInputs (DataLoadPre (π.pc code 139) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 139) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 139) 8 0 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 140) (addssXmmXmmEffect (π.pc code 140) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[58, 56, 55]
    (.letOp (n := 61) (.out (π.pc code 140) (addssXmmXmmEffect (π.pc code 140) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[58, 56, 55]
    (.letOp (n := 62) (.exec (π.pc code 140) (FpMasked (fun s => s.RIP = (π.pc code 140))) (addssXmmXmmEffect (π.pc code 140) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[58, 56, 55]
    (.letOp (n := 63) (.out (π.pc code 141) (pxorXmmXmmEffect (π.pc code 141) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[56, 56]
    (.letOp (n := 64) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (pxorXmmXmmEffect (π.pc code 141) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[56, 56]
    (.letOp (n := 65) (.out (π.pc code 142) (ucomissXmmXmmEffect (π.pc code 142) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 61, 60]
    (.letOp (n := 66) (.out (π.pc code 142) (ucomissXmmXmmEffect (π.pc code 142) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[63, 61, 60]
    (.letOp (n := 67) (.out (π.pc code 142) (ucomissXmmXmmEffect (π.pc code 142) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[63, 61, 60]
    (.letOp (n := 68) (.exec (π.pc code 142) (FpMasked (fun s => s.RIP = (π.pc code 142))) (ucomissXmmXmmEffect (π.pc code 142) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[63, 61, 60]
    (.letOp (n := 69) (.pure (condOp 7)) #v[66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 230, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 66), (19, 67), (22, 22), (23, 61), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 135) (movssXmmM32Effect (π.pc code 135) 7 0 (.sib 14 (some 1) 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 1] []) (.reg (.xmm 0))) #v[14, 1]
    (.letOp (n := 56) (.exec (π.pc code 135) (ForAllInputs (DataLoadPre (π.pc code 135) (fun s => AddrMode.addr (.sib 14 (some 1) 0 (.d8 0x8)) s ((π.pc code 135) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 135) 7 0 (.sib 14 (some 1) 0 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 57) (.out (π.pc code 136) (mulssXmmXmmEffect (π.pc code 136) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 136) (mulssXmmXmmEffect (π.pc code 136) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 59) (.exec (π.pc code 136) (FpMasked (fun s => s.RIP = (π.pc code 136))) (mulssXmmXmmEffect (π.pc code 136) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 137) (addssXmmXmmEffect (π.pc code 137) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 58, 57]
    (.letOp (n := 61) (.out (π.pc code 137) (addssXmmXmmEffect (π.pc code 137) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 58, 57]
    (.letOp (n := 62) (.exec (π.pc code 137) (FpMasked (fun s => s.RIP = (π.pc code 137))) (addssXmmXmmEffect (π.pc code 137) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 58, 57]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (movssXmmM32Effect (π.pc code 129) 7 0 (.sib 14 (some 1) 0 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 1] []) (.reg (.xmm 0))) #v[14, 1]
    (.letOp (n := 56) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.sib 14 (some 1) 0 (.d8 0x4)) s ((π.pc code 129) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 129) 7 0 (.sib 14 (some 1) 0 (.d8 0x4))) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 57) (.out (π.pc code 130) (leaR32Effect (π.pc code 130) 3 0 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (leaR32Effect (π.pc code 130) 3 0 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 131) (mulssXmmXmmEffect (π.pc code 131) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 131) (mulssXmmXmmEffect (π.pc code 131) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 131) (FpMasked (fun s => s.RIP = (π.pc code 131))) (mulssXmmXmmEffect (π.pc code 131) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 132) (addssXmmXmmEffect (π.pc code 132) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 60, 59]
    (.letOp (n := 63) (.out (π.pc code 132) (addssXmmXmmEffect (π.pc code 132) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 60, 59]
    (.letOp (n := 64) (.exec (π.pc code 132) (FpMasked (fun s => s.RIP = (π.pc code 132))) (addssXmmXmmEffect (π.pc code 132) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 60, 59]
    (.letOp (n := 65) (.out (π.pc code 133) (cmpR32R32Effect (π.pc code 133) 2 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[7, 57]
    (.letOp (n := 66) (.out (π.pc code 133) (cmpR32R32Effect (π.pc code 133) 2 7 0) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 0] []) (.flag .SF)) #v[7, 57]
    (.letOp (n := 67) (.out (π.pc code 133) (cmpR32R32Effect (π.pc code 133) 2 7 0) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 0] []) (.flag .OF)) #v[7, 57]
    (.letOp (n := 68) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (cmpR32R32Effect (π.pc code 133) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 57]
    (.letOp (n := 69) (.pure (condOp 14)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 13, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 60), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 12, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (20, 66), (21, 67), (22, 22), (23, 60), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movsxdR64R32Effect (π.pc code 120) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movsxdR64R32Effect (π.pc code 120) 3 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 121) (movR32M32LowEffect (π.pc code 121) 7 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 121) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 121) 7 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 122) (movssXmmM32Effect (π.pc code 122) 6 0 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[14, 55]
    (.letOp (n := 60) (.exec (π.pc code 122) (ForAllInputs (DataLoadPre (π.pc code 122) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 122) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 122) 6 0 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 61) (.out (π.pc code 123) (leaR64Effect (π.pc code 123) 1 (.abs (some 0) 2 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (leaR64Effect (π.pc code 123) 1 (.abs (some 0) 2 0x0)) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 124) (leaR32Effect (π.pc code 124) 3 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (leaR32Effect (π.pc code 124) 3 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 125) (mulssXmmXmmEffect (π.pc code 125) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 59, 39]
    (.letOp (n := 66) (.out (π.pc code 125) (mulssXmmXmmEffect (π.pc code 125) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[59, 59, 39]
    (.letOp (n := 67) (.exec (π.pc code 125) (FpMasked (fun s => s.RIP = (π.pc code 125))) (mulssXmmXmmEffect (π.pc code 125) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[59, 59, 39]
    (.letOp (n := 68) (.out (π.pc code 126) (addssXmmXmmEffect (π.pc code 126) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 66, 65]
    (.letOp (n := 69) (.out (π.pc code 126) (addssXmmXmmEffect (π.pc code 126) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 66, 65]
    (.letOp (n := 70) (.exec (π.pc code 126) (FpMasked (fun s => s.RIP = (π.pc code 126))) (addssXmmXmmEffect (π.pc code 126) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 66, 65]
    (.letOp (n := 71) (.out (π.pc code 127) (cmpR32R32Effect (π.pc code 127) 2 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[57, 63]
    (.letOp (n := 72) (.out (π.pc code 127) (cmpR32R32Effect (π.pc code 127) 2 7 0) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 0] []) (.flag .SF)) #v[57, 63]
    (.letOp (n := 73) (.out (π.pc code 127) (cmpR32R32Effect (π.pc code 127) 2 7 0) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 0] []) (.flag .OF)) #v[57, 63]
    (.letOp (n := 74) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (cmpR32R32Effect (π.pc code 127) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[57, 63]
    (.letOp (n := 75) (.pure (condOp 14)) #v[71, 72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 13, RegMap.args [(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 11, RegMap.args [(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 71), (20, 72), (21, 73), (22, 22), (23, 66), (24, 69), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 68), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (movR32M32LowEffect (π.pc code 115) 0 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 115) (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 115) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 115) 0 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 116) (movR32R32Effect (π.pc code 116) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (movR32R32Effect (π.pc code 116) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 117) (andR32Imm8Effect (π.pc code 117) 3 2 0xfc) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (andR32Imm8Effect (π.pc code 117) 3 2 0xfc) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 118) (testAlImm8Effect (π.pc code 118) 0x3) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (testAlImm8Effect (π.pc code 118) 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (movupsXmmM128Effect (π.pc code 101) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 101) (ForAllInputs (DataLoadPre (π.pc code 101) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 101) + BitVec.ofNat 64 3)) 16)) (movupsXmmM128Effect (π.pc code 101) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 102) (addR64Imm8Effect (π.pc code 102) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (addR64Imm8Effect (π.pc code 102) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 103) (mulpsXmmXmmEffect (π.pc code 103) 3 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 103) (mulpsXmmXmmEffect (π.pc code 103) 3 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[55, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 103) (FpMasked (fun s => s.RIP = (π.pc code 103))) (mulpsXmmXmmEffect (π.pc code 103) 3 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[55, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 104) (addssXmmXmmEffect (π.pc code 104) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 60, 59]
    (.letOp (n := 63) (.out (π.pc code 104) (addssXmmXmmEffect (π.pc code 104) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 60, 59]
    (.letOp (n := 64) (.exec (π.pc code 104) (FpMasked (fun s => s.RIP = (π.pc code 104))) (addssXmmXmmEffect (π.pc code 104) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 60, 59]
    (.letOp (n := 65) (.out (π.pc code 105) (movapsXmmXmmEffect (π.pc code 105) 3 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 0] []) (.reg (.xmm 2))) #v[60]
    (.letOp (n := 66) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movapsXmmXmmEffect (π.pc code 105) 3 2 0) (Reg.operands [.xmm 0] [])) #v[60]
    (.letOp (n := 67) (.out (π.pc code 106) (shufpsXmmXmmImm8Effect (π.pc code 106) 4 2 0 0x55) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0] []) (.reg (.xmm 2))) #v[65, 60]
    (.letOp (n := 68) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (shufpsXmmXmmImm8Effect (π.pc code 106) 4 2 0 0x55) (Reg.operands [.xmm 2, .xmm 0] [])) #v[65, 60]
    (.letOp (n := 69) (.out (π.pc code 107) (addssXmmXmmEffect (π.pc code 107) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[63, 67, 62]
    (.letOp (n := 70) (.out (π.pc code 107) (addssXmmXmmEffect (π.pc code 107) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[63, 67, 62]
    (.letOp (n := 71) (.exec (π.pc code 107) (FpMasked (fun s => s.RIP = (π.pc code 107))) (addssXmmXmmEffect (π.pc code 107) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[63, 67, 62]
    (.letOp (n := 72) (.out (π.pc code 108) (movapsXmmXmmEffect (π.pc code 108) 3 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 0] []) (.reg (.xmm 2))) #v[60]
    (.letOp (n := 73) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movapsXmmXmmEffect (π.pc code 108) 3 2 0) (Reg.operands [.xmm 0] [])) #v[60]
    (.letOp (n := 74) (.out (π.pc code 109) (unpckhpsXmmXmmEffect (π.pc code 109) 3 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0] []) (.reg (.xmm 2))) #v[72, 60]
    (.letOp (n := 75) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (unpckhpsXmmXmmEffect (π.pc code 109) 3 2 0) (Reg.operands [.xmm 2, .xmm 0] [])) #v[72, 60]
    (.letOp (n := 76) (.out (π.pc code 110) (shufpsXmmXmmImm8Effect (π.pc code 110) 4 0 0 0xff) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[60, 60]
    (.letOp (n := 77) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (shufpsXmmXmmImm8Effect (π.pc code 110) 4 0 0 0xff) (Reg.operands [.xmm 0, .xmm 0] [])) #v[60, 60]
    (.letOp (n := 78) (.out (π.pc code 111) (addssXmmXmmEffect (π.pc code 111) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[70, 74, 69]
    (.letOp (n := 79) (.out (π.pc code 111) (addssXmmXmmEffect (π.pc code 111) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[70, 74, 69]
    (.letOp (n := 80) (.exec (π.pc code 111) (FpMasked (fun s => s.RIP = (π.pc code 111))) (addssXmmXmmEffect (π.pc code 111) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[70, 74, 69]
    (.letOp (n := 81) (.out (π.pc code 112) (addssXmmXmmEffect (π.pc code 112) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[79, 76, 78]
    (.letOp (n := 82) (.out (π.pc code 112) (addssXmmXmmEffect (π.pc code 112) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[79, 76, 78]
    (.letOp (n := 83) (.exec (π.pc code 112) (FpMasked (fun s => s.RIP = (π.pc code 112))) (addssXmmXmmEffect (π.pc code 112) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[79, 76, 78]
    (.letOp (n := 84) (.out (π.pc code 113) (cmpR64R64Effect (π.pc code 113) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[57, 2]
    (.letOp (n := 85) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (cmpR64R64Effect (π.pc code 113) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 86) (.pure (condOp 5)) #v[84]
    (.terminate (.condBr (Fin.last 86) ⟨.local 8, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩ ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 84), (22, 22), (23, 76), (24, 82), (25, 74), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩)))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movR32M32LowEffect (π.pc code 89) 2 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 89) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 89) 2 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 91) (pxorXmmXmmEffect (π.pc code 91) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (pxorXmmXmmEffect (π.pc code 91) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 92) (shrR32Effect (π.pc code 92) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (shrR32Effect (π.pc code 92) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 93) (shlR64Effect (π.pc code 93) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (shlR64Effect (π.pc code 93) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 94) (addR64R64Effect (π.pc code 94) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 14] []) (.reg (.gpr 2))) #v[63, 14]
    (.letOp (n := 66) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (addR64R64Effect (π.pc code 94) 2 14) (Reg.operands [.gpr 2, .gpr 14] [])) #v[63, 14]
    (.letOp (n := 67) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (fun _ => nopEffect (π.pc code 95) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (fun _ => nopEffect (π.pc code 96) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (fun _ => nopEffect (π.pc code 97) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (fun _ => nopEffect (π.pc code 98) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (fun _ => nopEffect (π.pc code 99) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (fun _ => nopEffect (π.pc code 100) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 57), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (leaR64Effect (π.pc code 77) 0 (.base 7 (.d32 0xb0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (leaR64Effect (π.pc code 77) 0 (.base 7 (.d32 0xb0))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 78) (pxorXmmXmmEffect (π.pc code 78) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3] []) (.reg (.xmm 3))) #v[26, 26]
    (.letOp (n := 58) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (pxorXmmXmmEffect (π.pc code 78) 4 3 3) (Reg.operands [.xmm 3, .xmm 3] [])) #v[26, 26]
    (.letOp (n := 59) (.out (π.pc code 79) (xorR32R32Effect (π.pc code 79) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (xorR32R32Effect (π.pc code 79) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xb0)) s ((π.pc code 80) + BitVec.ofNat 64 12)) 8)) (movM64Imm32Effect (π.pc code 80) (.sib 4 none 0 (.d32 0xb0)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 81) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 81) 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 63) (.out (π.pc code 82) (leaR64Effect (π.pc code 82) 0 (.base 7 (.d32 0xc0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (leaR64Effect (π.pc code 82) 0 (.base 7 (.d32 0xc0))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 83) (xorR32R32Effect (π.pc code 83) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (xorR32R32Effect (π.pc code 83) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 84) (cvtsi2ssXmmR32Effect (π.pc code 84) 4 3 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .gpr 2, .mxcsr] []) (.reg (.mxcsr))) #v[57, 2, 39]
    (.letOp (n := 68) (.out (π.pc code 84) (cvtsi2ssXmmR32Effect (π.pc code 84) 4 3 2) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .gpr 2, .mxcsr] []) (.reg (.xmm 3))) #v[57, 2, 39]
    (.letOp (n := 69) (.exec (π.pc code 84) (FpMasked (fun s => s.RIP = (π.pc code 84))) (cvtsi2ssXmmR32Effect (π.pc code 84) 4 3 2) (Reg.operands [.xmm 3, .gpr 2, .mxcsr] [])) #v[57, 2, 39]
    (.letOp (n := 70) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 85) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 85) 8 (.sib 4 none 0 (.d8 0x2c)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe0)) s ((π.pc code 86) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 86) 0 (.sib 4 none 0 (.d32 0xe0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 72) (.out (π.pc code 87) (cmpR32Imm8Effect (π.pc code 87) 4 9 0x2) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 73) (.out (π.pc code 87) (cmpR32Imm8Effect (π.pc code 87) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 74) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (cmpR32Imm8Effect (π.pc code 87) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 75) (.pure (condOp 6)) #v[72, 73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 153, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 72), (19, 73), (22, 22), (24, 24), (25, 25), (26, 68), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 7, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 72), (19, 73), (22, 22), (24, 24), (25, 25), (26, 68), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 67), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (leaR64Effect (π.pc code 62) 0 (.abs (some 5) 2 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (leaR64Effect (π.pc code 62) 0 (.abs (some 5) 2 0x0)) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 63) (ForAllInputs (DataStorePre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 63) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 64) (movsxdR64R32Effect (π.pc code 64) 3 0 11) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11] []) (.reg (.gpr 0))) #v[11]
    (.letOp (n := 59) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movsxdR64R32Effect (π.pc code 64) 3 0 11) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 60) (.exec (π.pc code 65) (ForAllInputs (DataStorePre (π.pc code 65) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x78)) s ((π.pc code 65) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 65) 0 (.sib 4 none 0 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 61) (.out (π.pc code 66) (shlR64Effect (π.pc code 66) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (shlR64Effect (π.pc code 66) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[58]
    (.letOp (n := 63) (.exec (π.pc code 67) (ForAllInputs (DataStorePre (π.pc code 67) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf0)) s ((π.pc code 67) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d32 0xf0))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 64) (.out (π.pc code 68) (movR64R64Effect (π.pc code 68) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 65) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (movR64R64Effect (π.pc code 68) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 66) (.out (π.pc code 69) (cdqeEffect (π.pc code 69) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (cdqeEffect (π.pc code 69) 2) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 70) (shlR64Effect (π.pc code 70) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (shlR64Effect (π.pc code 70) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x98)) s ((π.pc code 71) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 71) 0 (.sib 4 none 0 (.d32 0x98))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[68, 4]
    (.letOp (n := 71) (.out (π.pc code 72) (movsxdR64M32Effect (π.pc code 72) 8 0 (.sib 4 none 0 (.d32 0x110))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s ((π.pc code 72) + BitVec.ofNat 64 8)) 4)) (movsxdR64M32Effect (π.pc code 72) 8 0 (.sib 4 none 0 (.d32 0x110))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.out (π.pc code 73) (shlR64Effect (π.pc code 73) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (shlR64Effect (π.pc code 73) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 74) (ForAllInputs (DataStorePre (π.pc code 74) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xf8)) s ((π.pc code 74) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 74) 0 (.sib 4 none 0 (.d32 0xf8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[73, 4]
    (.letOp (n := 76) (.out (π.pc code 75) (testR32R32Effect (π.pc code 75) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 77) (.out (π.pc code 75) (testR32R32Effect (π.pc code 75) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[2, 2]
    (.letOp (n := 78) (.out (π.pc code 75) (testR32R32Effect (π.pc code 75) 2 2 2) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 2] []) (.flag .OF)) #v[2, 2]
    (.letOp (n := 79) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (testR32R32Effect (π.pc code 75) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 80) (.pure (condOp 14)) #v[76, 77, 78]
    (.terminate (.condBr (Fin.last 80) ⟨.local 227, RegMap.args [(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (20, 77), (21, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩ ⟨.local 6, RegMap.args [(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (20, 77), (21, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movsxdR64M32Effect (π.pc code 46) 8 5 (.sib 4 none 0 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 46) + BitVec.ofNat 64 8)) 4)) (movsxdR64M32Effect (π.pc code 46) 8 5 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 47) (movR32M32LowEffect (π.pc code 47) 3 (.sib 4 none 0 (.d8 0x4c))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 47) 3 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 48) (leaR32Effect (π.pc code 48) 4 1 (.base 11 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 11] []) (.reg (.gpr 1))) #v[11]
    (.letOp (n := 60) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (leaR32Effect (π.pc code 48) 4 1 (.base 11 (.d8 0xff))) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 61) (.out (π.pc code 49) (movR64M64Effect (π.pc code 49) 7 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 49) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 49) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 50) (movR32M32LowEffect (π.pc code 50) 2 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 50) 2 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 51) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 51) 1 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 66) (.out (π.pc code 52) (movR32R32Effect (π.pc code 52) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32R32Effect (π.pc code 52) 2 0 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 68) (.out (π.pc code 53) (movR32R32Effect (π.pc code 53) 3 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[57]
    (.letOp (n := 69) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32R32Effect (π.pc code 53) 3 13 3) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 70) (.out (π.pc code 54) (imulR32R32Effect (π.pc code 54) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[66, 57]
    (.letOp (n := 71) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (imulR32R32Effect (π.pc code 54) 3 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[66, 57]
    (.letOp (n := 72) (.out (π.pc code 55) (leaR32Effect (π.pc code 55) 4 3 (.base 13 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 13] []) (.reg (.gpr 3))) #v[68]
    (.letOp (n := 73) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (leaR32Effect (π.pc code 55) 4 3 (.base 13 (.d8 0x1))) (Reg.operands [.gpr 13] [])) #v[68]
    (.letOp (n := 74) (.out (π.pc code 56) (movR64M64Effect (π.pc code 56) 12 (.base 7 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 75) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.base 7 (.d8 0x30)) s ((π.pc code 56) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 56) 12 (.base 7 (.d8 0x30))) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 76) (.exec (π.pc code 57) (ForAllInputs (DataStorePre (π.pc code 57) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 57) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 57) 3 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[72, 4]
    (.letOp (n := 77) (.out (π.pc code 58) (leaR32Effect (π.pc code 58) 4 9 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[63]
    (.letOp (n := 78) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (leaR32Effect (π.pc code 58) 4 9 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 79) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 3 (.base 7 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[61]
    (.letOp (n := 80) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.base 7 (.d32 0x90)) s ((π.pc code 59) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 59) 3 (.base 7 (.d32 0x90))) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 81) (.out (π.pc code 60) (cdqeEffect (π.pc code 60) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[70]
    (.letOp (n := 82) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cdqeEffect (π.pc code 60) 2) (Reg.operands [.gpr 0] [])) #v[70]
    (.letOp (n := 83) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xe8)) s ((π.pc code 61) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d32 0xe8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[81, 4]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 81), (1, 59), (2, 63), (3, 79), (4, 4), (5, 55), (6, 6), (7, 61), (9, 77), (11, 11), (12, 74), (13, 68), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movR32M32LowEffect (π.pc code 42) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 42) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 42) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 43) (movR32M32Effect (π.pc code 43) 11 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 43) 11 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 44) (testR32R32Effect (π.pc code 44) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.out (π.pc code 44) (testR32R32Effect (π.pc code 44) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 44) (testR32R32Effect (π.pc code 44) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (testR32R32Effect (π.pc code 44) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 225, RegMap.args [(3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 4, RegMap.args [(3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR32R32Effect (π.pc code 28) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR32R32Effect (π.pc code 28) 3 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 29) (cdqEffect (π.pc code 29) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cdqEffect (π.pc code 29) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 30) (idivR32Effect (π.pc code 30) 2 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[1, 57, 55]
    (.letOp (n := 60) (.exec (π.pc code 30) (DivPre (fun s => s.RIP = (π.pc code 30)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 1 : Operand 32).read s))) (idivR32Effect (π.pc code 30) 2 1) (Reg.operands [.gpr 1, .gpr 2, .gpr 0] [])) #v[1, 57, 55]
    (.letOp (n := 61) (.out (π.pc code 31) (movR64M64Effect (π.pc code 31) 2 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 31) 2 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 64) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 65) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 66) (.out (π.pc code 34) (shlR64Effect (π.pc code 34) 4 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 67) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (shlR64Effect (π.pc code 34) 4 7 2) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 68) (.out (π.pc code 35) (imulR32R32Effect (π.pc code 35) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[64, 6]
    (.letOp (n := 69) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (imulR32R32Effect (π.pc code 35) 3 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[64, 6]
    (.letOp (n := 70) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xa8)) s ((π.pc code 36) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[66, 4]
    (.letOp (n := 71) (.out (π.pc code 37) (cdqeEffect (π.pc code 37) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (cdqeEffect (π.pc code 37) 2) (Reg.operands [.gpr 0] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 38) (leaR64Effect (π.pc code 38) 6 (.sib 2 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2, .gpr 0] []) (.reg (.gpr 6))) #v[61, 71]
    (.letOp (n := 74) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (leaR64Effect (π.pc code 38) 6 (.sib 2 (some 0) 2 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[61, 71]
    (.letOp (n := 75) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[66]
    (.letOp (n := 76) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 2 7) (Reg.operands [.gpr 7] [])) #v[66]
    (.letOp (n := 77) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 78) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 79) (.out (π.pc code 41) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 42)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 41) (ForAllInputs (DataPushPre (π.pc code 41))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 42)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 81) (.const ⟨64, π.pc code 42⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 71), (1, 1), (2, 75), (3, 3), (4, 79), (5, 5), (6, 73), (7, 77), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 81) }))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4c)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 14) 2 (.sib 4 none 0 (.d8 0x4c))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 15) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 15) 8 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 57) (.out (π.pc code 16) (imulR32R32Effect (π.pc code 16) 3 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[0, 7]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (imulR32R32Effect (π.pc code 16) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 59) (.out (π.pc code 17) (cdqEffect (π.pc code 17) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (cdqEffect (π.pc code 17) 1) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 18) (idivR32Effect (π.pc code 18) 2 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[1, 59, 57]
    (.letOp (n := 62) (.exec (π.pc code 18) (DivPre (fun s => s.RIP = (π.pc code 18)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 1 : Operand 32).read s))) (idivR32Effect (π.pc code 18) 2 1) (Reg.operands [.gpr 1, .gpr 2, .gpr 0] [])) #v[1, 59, 57]
    (.letOp (n := 63) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x88)) s ((π.pc code 19) + BitVec.ofNat 64 7)) 4)) (movM32R32LowEffect (π.pc code 19) 0 (.sib 4 none 0 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 64) (.out (π.pc code 20) (movR32R32Effect (π.pc code 20) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 65) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32R32Effect (π.pc code 20) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 66) (.out (π.pc code 21) (cdqEffect (π.pc code 21) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (cdqEffect (π.pc code 21) 1) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 22) (idivR32Effect (π.pc code 22) 2 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[7, 66, 64]
    (.letOp (n := 69) (.exec (π.pc code 22) (DivPre (fun s => s.RIP = (π.pc code 22)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 7 : Operand 32).read s))) (idivR32Effect (π.pc code 22) 2 7) (Reg.operands [.gpr 7, .gpr 2, .gpr 0] [])) #v[7, 66, 64]
    (.letOp (n := 70) (.out (π.pc code 23) (movsxdR64R32Effect (π.pc code 23) 3 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 8] []) (.reg (.gpr 7))) #v[8]
    (.letOp (n := 71) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movsxdR64R32Effect (π.pc code 23) 3 7 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 72) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xd8)) s ((π.pc code 24) + BitVec.ofNat 64 8)) 8)) (movM64R64Effect (π.pc code 24) 7 (.sib 4 none 0 (.d32 0xd8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[70, 4]
    (.letOp (n := 73) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x8c)) s ((π.pc code 25) + BitVec.ofNat 64 7)) 4)) (movM32R32LowEffect (π.pc code 25) 0 (.sib 4 none 0 (.d32 0x8c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[68, 4]
    (.letOp (n := 74) (.out (π.pc code 26) (movR32M32LowEffect (π.pc code 26) 0 (.base 3 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 75) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 3 (.d8 0x4)) s ((π.pc code 26) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 26) 0 (.base 3 (.d8 0x4))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 76) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x110)) s ((π.pc code 27) + BitVec.ofNat 64 7)) 4)) (movM32R32LowEffect (π.pc code 27) 0 (.sib 4 none 0 (.d32 0x110))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[74, 4]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 74), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 70), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm32Effect (π.pc code 7) 4 0x138) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm32Effect (π.pc code 7) 4 0x138) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 8) (movR32M32LowEffect (π.pc code 8) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 8) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 8) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.out (π.pc code 9) (movR32M32LowEffect (π.pc code 9) 1 (.base 3 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 3 (.d8 0xc)) s ((π.pc code 9) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 9) 1 (.base 3 (.d8 0xc))) (Reg.operands [.gpr 3] [])) #v[67]
    (.letOp (n := 75) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 14 (.base 7 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7] []) (.reg (.gpr 14))) #v[7]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d32 0x88)) s ((π.pc code 10) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 10) 14 (.base 7 (.d32 0x88))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 77) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 11) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 11) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 69]
    (.letOp (n := 78) (.out (π.pc code 12) (movR32M32LowEffect (π.pc code 12) 7 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 79) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 12) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 12) 7 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 80) (.out (π.pc code 13) (movR32R32Effect (π.pc code 13) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[71]
    (.letOp (n := 81) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32R32Effect (π.pc code 13) 3 8 0) (Reg.operands [.gpr 0] [])) #v[71]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 71), (1, 73), (2, 2), (3, 67), (4, 69), (5, 5), (6, 6), (7, 78), (8, 80), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 75), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) (.node (b127 π) .nil .nil) (.node (b191 π) .nil .nil)) (.node (b95 π) (.node
    (b159 π) .nil .nil) (.node (b223 π) .nil .nil))) (.node (b47 π) (.node (b79 π) (.node
    (b143 π) .nil .nil) (.node (b207 π) .nil .nil)) (.node (b111 π) (.node
    (b175 π) .nil .nil) .nil))) (.node (b23 π) (.node (b39 π) (.node (b71 π) (.node
    (b135 π) .nil .nil) (.node (b199 π) .nil .nil)) (.node (b103 π) (.node (b167 π) .nil .nil)
    (.node (b231 π) .nil .nil))) (.node (b55 π) (.node (b87 π) (.node (b151 π) .nil .nil) (.node
    (b215 π) .nil .nil)) (.node (b119 π) (.node (b183 π) .nil .nil) .nil)))) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) (.node (b67 π) (.node (b131 π) .nil .nil) (.node (b195 π) .nil .nil))
    (.node (b99 π) (.node (b163 π) .nil .nil) (.node (b227 π) .nil .nil))) (.node (b51 π) (.node
    (b83 π) (.node (b147 π) .nil .nil) (.node (b211 π) .nil .nil)) (.node (b115 π) (.node
    (b179 π) .nil .nil) .nil))) (.node (b27 π) (.node (b43 π) (.node (b75 π) (.node
    (b139 π) .nil .nil) (.node (b203 π) .nil .nil)) (.node (b107 π) (.node
    (b171 π) .nil .nil) .nil)) (.node (b59 π) (.node (b91 π) (.node (b155 π) .nil .nil) (.node
    (b219 π) .nil .nil)) (.node (b123 π) (.node (b187 π) .nil .nil) .nil))))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) (.node (b65 π) (.node (b129 π) .nil .nil) (.node
    (b193 π) .nil .nil)) (.node (b97 π) (.node (b161 π) .nil .nil) (.node (b225 π) .nil .nil)))
    (.node (b49 π) (.node (b81 π) (.node (b145 π) .nil .nil) (.node (b209 π) .nil .nil)) (.node
    (b113 π) (.node (b177 π) .nil .nil) .nil))) (.node (b25 π) (.node (b41 π) (.node (b73 π)
    (.node (b137 π) .nil .nil) (.node (b201 π) .nil .nil)) (.node (b105 π) (.node
    (b169 π) .nil .nil) .nil)) (.node (b57 π) (.node (b89 π) (.node (b153 π) .nil .nil) (.node
    (b217 π) .nil .nil)) (.node (b121 π) (.node (b185 π) .nil .nil) .nil)))) (.node (b13 π) (.node
    (b21 π) (.node (b37 π) (.node (b69 π) (.node (b133 π) .nil .nil) (.node (b197 π) .nil .nil))
    (.node (b101 π) (.node (b165 π) .nil .nil) (.node (b229 π) .nil .nil))) (.node (b53 π) (.node
    (b85 π) (.node (b149 π) .nil .nil) (.node (b213 π) .nil .nil)) (.node (b117 π) (.node
    (b181 π) .nil .nil) .nil))) (.node (b29 π) (.node (b45 π) (.node (b77 π) (.node
    (b141 π) .nil .nil) (.node (b205 π) .nil .nil)) (.node (b109 π) (.node
    (b173 π) .nil .nil) .nil)) (.node (b61 π) (.node (b93 π) (.node (b157 π) .nil .nil) (.node
    (b221 π) .nil .nil)) (.node (b125 π) (.node (b189 π) .nil .nil) .nil)))))) (.node (b2 π)
    (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node (b64 π) (.node
    (b128 π) .nil .nil) (.node (b192 π) .nil .nil)) (.node (b96 π) (.node (b160 π) .nil .nil)
    (.node (b224 π) .nil .nil))) (.node (b48 π) (.node (b80 π) (.node (b144 π) .nil .nil) (.node
    (b208 π) .nil .nil)) (.node (b112 π) (.node (b176 π) .nil .nil) .nil))) (.node (b24 π) (.node
    (b40 π) (.node (b72 π) (.node (b136 π) .nil .nil) (.node (b200 π) .nil .nil)) (.node (b104 π)
    (.node (b168 π) .nil .nil) (.node (b232 π) .nil .nil))) (.node (b56 π) (.node (b88 π) (.node
    (b152 π) .nil .nil) (.node (b216 π) .nil .nil)) (.node (b120 π) (.node
    (b184 π) .nil .nil) .nil)))) (.node (b12 π) (.node (b20 π) (.node (b36 π) (.node (b68 π)
    (.node (b132 π) .nil .nil) (.node (b196 π) .nil .nil)) (.node (b100 π) (.node
    (b164 π) .nil .nil) (.node (b228 π) .nil .nil))) (.node (b52 π) (.node (b84 π) (.node
    (b148 π) .nil .nil) (.node (b212 π) .nil .nil)) (.node (b116 π) (.node
    (b180 π) .nil .nil) .nil))) (.node (b28 π) (.node (b44 π) (.node (b76 π) (.node
    (b140 π) .nil .nil) (.node (b204 π) .nil .nil)) (.node (b108 π) (.node
    (b172 π) .nil .nil) .nil)) (.node (b60 π) (.node (b92 π) (.node (b156 π) .nil .nil) (.node
    (b220 π) .nil .nil)) (.node (b124 π) (.node (b188 π) .nil .nil) .nil))))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) (.node (b66 π) (.node (b130 π) .nil .nil) (.node
    (b194 π) .nil .nil)) (.node (b98 π) (.node (b162 π) .nil .nil) (.node (b226 π) .nil .nil)))
    (.node (b50 π) (.node (b82 π) (.node (b146 π) .nil .nil) (.node (b210 π) .nil .nil)) (.node
    (b114 π) (.node (b178 π) .nil .nil) .nil))) (.node (b26 π) (.node (b42 π) (.node (b74 π)
    (.node (b138 π) .nil .nil) (.node (b202 π) .nil .nil)) (.node (b106 π) (.node
    (b170 π) .nil .nil) .nil)) (.node (b58 π) (.node (b90 π) (.node (b154 π) .nil .nil) (.node
    (b218 π) .nil .nil)) (.node (b122 π) (.node (b186 π) .nil .nil) .nil)))) (.node (b14 π) (.node
    (b22 π) (.node (b38 π) (.node (b70 π) (.node (b134 π) .nil .nil) (.node (b198 π) .nil .nil))
    (.node (b102 π) (.node (b166 π) .nil .nil) (.node (b230 π) .nil .nil))) (.node (b54 π) (.node
    (b86 π) (.node (b150 π) .nil .nil) (.node (b214 π) .nil .nil)) (.node (b118 π) (.node
    (b182 π) .nil .nil) .nil))) (.node (b30 π) (.node (b46 π) (.node (b78 π) (.node
    (b142 π) .nil .nil) (.node (b206 π) .nil .nil)) (.node (b110 π) (.node
    (b174 π) .nil .nil) .nil)) (.node (b62 π) (.node (b94 π) (.node (b158 π) .nil .nil) (.node
    (b222 π) .nil .nil)) (.node (b126 π) (.node (b190 π) .nil .nil) .nil)))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"forward", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x402ab0 : Nat := 0
noncomputable abbrev block_0x402adb : Nat := 1
noncomputable abbrev block_0x402b12 : Nat := 2
noncomputable abbrev block_0x402b43 : Nat := 3
noncomputable abbrev block_0x402b53 : Nat := 4
noncomputable abbrev block_0x402b99 : Nat := 5
noncomputable abbrev block_0x402be7 : Nat := 6
noncomputable abbrev block_0x402c2e : Nat := 7
noncomputable abbrev block_0x402c80 : Nat := 8
noncomputable abbrev block_0x402cb0 : Nat := 9
noncomputable abbrev block_0x402cbd : Nat := 10
noncomputable abbrev block_0x402ce1 : Nat := 11
noncomputable abbrev block_0x402cf7 : Nat := 12
noncomputable abbrev block_0x402d06 : Nat := 13
noncomputable abbrev block_0x402d23 : Nat := 14
noncomputable abbrev block_0x402d33 : Nat := 15
noncomputable abbrev block_0x402d40 : Nat := 16
noncomputable abbrev block_0x402d55 : Nat := 17
noncomputable abbrev block_0x402d69 : Nat := 18
noncomputable abbrev block_0x402d73 : Nat := 19
noncomputable abbrev block_0x402d89 : Nat := 20
noncomputable abbrev block_0x402da5 : Nat := 21
noncomputable abbrev block_0x402db4 : Nat := 22
noncomputable abbrev block_0x402dbb : Nat := 23
noncomputable abbrev block_0x402dea : Nat := 24
noncomputable abbrev block_0x402df5 : Nat := 25
noncomputable abbrev block_0x402e08 : Nat := 26
noncomputable abbrev block_0x402e5d : Nat := 27
noncomputable abbrev block_0x402e75 : Nat := 28
noncomputable abbrev block_0x402eb2 : Nat := 29
noncomputable abbrev block_0x402ed8 : Nat := 30
noncomputable abbrev block_0x402efb : Nat := 31
noncomputable abbrev block_0x402f09 : Nat := 32
noncomputable abbrev block_0x402f50 : Nat := 33
noncomputable abbrev block_0x402f71 : Nat := 34
noncomputable abbrev block_0x402f94 : Nat := 35
noncomputable abbrev block_0x402fb0 : Nat := 36
noncomputable abbrev block_0x402fe8 : Nat := 37
noncomputable abbrev block_0x403019 : Nat := 38
noncomputable abbrev block_0x403050 : Nat := 39
noncomputable abbrev block_0x40305d : Nat := 40
noncomputable abbrev block_0x403065 : Nat := 41
noncomputable abbrev block_0x403094 : Nat := 42
noncomputable abbrev block_0x4030bf : Nat := 43
noncomputable abbrev block_0x4030d1 : Nat := 44
noncomputable abbrev block_0x4030fc : Nat := 45
noncomputable abbrev block_0x403120 : Nat := 46
noncomputable abbrev block_0x40316b : Nat := 47
noncomputable abbrev block_0x4031af : Nat := 48
noncomputable abbrev block_0x4031b2 : Nat := 49
noncomputable abbrev block_0x4031bd : Nat := 50
noncomputable abbrev block_0x4031c0 : Nat := 51
noncomputable abbrev block_0x403200 : Nat := 52
noncomputable abbrev block_0x403235 : Nat := 53
noncomputable abbrev block_0x40323f : Nat := 54
noncomputable abbrev block_0x403260 : Nat := 55
noncomputable abbrev block_0x403281 : Nat := 56
noncomputable abbrev block_0x40329a : Nat := 57
noncomputable abbrev block_0x4032a7 : Nat := 58
noncomputable abbrev block_0x4032ae : Nat := 59
noncomputable abbrev block_0x4032c9 : Nat := 60
noncomputable abbrev block_0x4032d1 : Nat := 61
noncomputable abbrev block_0x4032dc : Nat := 62
noncomputable abbrev block_0x4032e7 : Nat := 63
noncomputable abbrev block_0x403300 : Nat := 64
noncomputable abbrev block_0x403310 : Nat := 65
noncomputable abbrev block_0x403320 : Nat := 66
noncomputable abbrev block_0x403335 : Nat := 67
noncomputable abbrev block_0x403350 : Nat := 68
noncomputable abbrev block_0x403369 : Nat := 69
noncomputable abbrev block_0x40337d : Nat := 70
noncomputable abbrev block_0x40338f : Nat := 71
noncomputable abbrev block_0x4033c0 : Nat := 72
noncomputable abbrev block_0x4033d3 : Nat := 73
noncomputable abbrev block_0x4033e3 : Nat := 74
noncomputable abbrev block_0x4033ef : Nat := 75
noncomputable abbrev block_0x40341b : Nat := 76
noncomputable abbrev block_0x403420 : Nat := 77
noncomputable abbrev block_0x403438 : Nat := 78
noncomputable abbrev block_0x403463 : Nat := 79
noncomputable abbrev block_0x40347a : Nat := 80
noncomputable abbrev block_0x40348b : Nat := 81
noncomputable abbrev block_0x403499 : Nat := 82
noncomputable abbrev block_0x4034ad : Nat := 83
noncomputable abbrev block_0x4034b8 : Nat := 84
noncomputable abbrev block_0x4034e0 : Nat := 85
noncomputable abbrev block_0x4034fb : Nat := 86
noncomputable abbrev block_0x403506 : Nat := 87
noncomputable abbrev block_0x403512 : Nat := 88
noncomputable abbrev block_0x403545 : Nat := 89
noncomputable abbrev block_0x40354c : Nat := 90
noncomputable abbrev block_0x403564 : Nat := 91
noncomputable abbrev block_0x40357d : Nat := 92
noncomputable abbrev block_0x403596 : Nat := 93
noncomputable abbrev block_0x4035a0 : Nat := 94
noncomputable abbrev block_0x4035bc : Nat := 95
noncomputable abbrev block_0x4035d9 : Nat := 96
noncomputable abbrev block_0x4035e0 : Nat := 97
noncomputable abbrev block_0x4035ff : Nat := 98
noncomputable abbrev block_0x403615 : Nat := 99
noncomputable abbrev block_0x403631 : Nat := 100
noncomputable abbrev block_0x403658 : Nat := 101
noncomputable abbrev block_0x403666 : Nat := 102
noncomputable abbrev block_0x403670 : Nat := 103
noncomputable abbrev block_0x403684 : Nat := 104
noncomputable abbrev block_0x403695 : Nat := 105
noncomputable abbrev block_0x40369e : Nat := 106
noncomputable abbrev block_0x4036b8 : Nat := 107
noncomputable abbrev block_0x4036c9 : Nat := 108
noncomputable abbrev block_0x4036d3 : Nat := 109
noncomputable abbrev block_0x4036eb : Nat := 110
noncomputable abbrev block_0x4036f0 : Nat := 111
noncomputable abbrev block_0x403703 : Nat := 112
noncomputable abbrev block_0x403721 : Nat := 113
noncomputable abbrev block_0x403740 : Nat := 114
noncomputable abbrev block_0x403770 : Nat := 115
noncomputable abbrev block_0x403780 : Nat := 116
noncomputable abbrev block_0x4037a5 : Nat := 117
noncomputable abbrev block_0x4037c0 : Nat := 118
noncomputable abbrev block_0x4037ed : Nat := 119
noncomputable abbrev block_0x4037fd : Nat := 120
noncomputable abbrev block_0x40381a : Nat := 121
noncomputable abbrev block_0x40382e : Nat := 122
noncomputable abbrev block_0x40383c : Nat := 123
noncomputable abbrev block_0x403854 : Nat := 124
noncomputable abbrev block_0x403870 : Nat := 125
noncomputable abbrev block_0x40387d : Nat := 126
noncomputable abbrev block_0x403887 : Nat := 127
noncomputable abbrev block_0x4038bd : Nat := 128
noncomputable abbrev block_0x4038c2 : Nat := 129
noncomputable abbrev block_0x4038e1 : Nat := 130
noncomputable abbrev block_0x4038f9 : Nat := 131
noncomputable abbrev block_0x40392f : Nat := 132
noncomputable abbrev block_0x403957 : Nat := 133
noncomputable abbrev block_0x403964 : Nat := 134
noncomputable abbrev block_0x403990 : Nat := 135
noncomputable abbrev block_0x4039b2 : Nat := 136
noncomputable abbrev block_0x4039e0 : Nat := 137
noncomputable abbrev block_0x4039e8 : Nat := 138
noncomputable abbrev block_0x403a0b : Nat := 139
noncomputable abbrev block_0x403a34 : Nat := 140
noncomputable abbrev block_0x403a42 : Nat := 141
noncomputable abbrev block_0x403a78 : Nat := 142
noncomputable abbrev block_0x403a8c : Nat := 143
noncomputable abbrev block_0x403a96 : Nat := 144
noncomputable abbrev block_0x403aa1 : Nat := 145
noncomputable abbrev block_0x403abb : Nat := 146
noncomputable abbrev block_0x403aca : Nat := 147
noncomputable abbrev block_0x403ad3 : Nat := 148
noncomputable abbrev block_0x403aeb : Nat := 149
noncomputable abbrev block_0x403af2 : Nat := 150
noncomputable abbrev block_0x403b06 : Nat := 151
noncomputable abbrev block_0x403b30 : Nat := 152
noncomputable abbrev block_0x403b4a : Nat := 153
noncomputable abbrev block_0x403b55 : Nat := 154
noncomputable abbrev block_0x403b61 : Nat := 155
noncomputable abbrev block_0x403b7f : Nat := 156
noncomputable abbrev block_0x403b89 : Nat := 157
noncomputable abbrev block_0x403b9d : Nat := 158
noncomputable abbrev block_0x403bb8 : Nat := 159
noncomputable abbrev block_0x403bde : Nat := 160
noncomputable abbrev block_0x403c01 : Nat := 161
noncomputable abbrev block_0x403c1b : Nat := 162
noncomputable abbrev block_0x403c40 : Nat := 163
noncomputable abbrev block_0x403c49 : Nat := 164
noncomputable abbrev block_0x403c63 : Nat := 165
noncomputable abbrev block_0x403c67 : Nat := 166
noncomputable abbrev block_0x403c7d : Nat := 167
noncomputable abbrev block_0x403c8a : Nat := 168
noncomputable abbrev block_0x403cad : Nat := 169
noncomputable abbrev block_0x403cb2 : Nat := 170
noncomputable abbrev block_0x403cd4 : Nat := 171
noncomputable abbrev block_0x403cde : Nat := 172
noncomputable abbrev block_0x403ce8 : Nat := 173
noncomputable abbrev block_0x403d0a : Nat := 174
noncomputable abbrev block_0x403d14 : Nat := 175
noncomputable abbrev block_0x403d30 : Nat := 176
noncomputable abbrev block_0x403d32 : Nat := 177
noncomputable abbrev block_0x403d51 : Nat := 178
noncomputable abbrev block_0x403d56 : Nat := 179
noncomputable abbrev block_0x403d6b : Nat := 180
noncomputable abbrev block_0x403d6d : Nat := 181
noncomputable abbrev block_0x403d8c : Nat := 182
noncomputable abbrev block_0x403daa : Nat := 183
noncomputable abbrev block_0x403db5 : Nat := 184
noncomputable abbrev block_0x403dbb : Nat := 185
noncomputable abbrev block_0x403ddd : Nat := 186
noncomputable abbrev block_0x403de2 : Nat := 187
noncomputable abbrev block_0x403df3 : Nat := 188
noncomputable abbrev block_0x403df7 : Nat := 189
noncomputable abbrev block_0x403e07 : Nat := 190
noncomputable abbrev block_0x403e18 : Nat := 191
noncomputable abbrev block_0x403e48 : Nat := 192
noncomputable abbrev block_0x403e5a : Nat := 193
noncomputable abbrev block_0x403e82 : Nat := 194
noncomputable abbrev block_0x403e9c : Nat := 195
noncomputable abbrev block_0x403ec7 : Nat := 196
noncomputable abbrev block_0x403ed7 : Nat := 197
noncomputable abbrev block_0x403eeb : Nat := 198
noncomputable abbrev block_0x403ef5 : Nat := 199
noncomputable abbrev block_0x403f09 : Nat := 200
noncomputable abbrev block_0x403f26 : Nat := 201
noncomputable abbrev block_0x403f35 : Nat := 202
noncomputable abbrev block_0x403f3e : Nat := 203
noncomputable abbrev block_0x403f69 : Nat := 204
noncomputable abbrev block_0x403f70 : Nat := 205
noncomputable abbrev block_0x403f83 : Nat := 206
noncomputable abbrev block_0x403f99 : Nat := 207
noncomputable abbrev block_0x403fbd : Nat := 208
noncomputable abbrev block_0x403fd2 : Nat := 209
noncomputable abbrev block_0x404009 : Nat := 210
noncomputable abbrev block_0x404022 : Nat := 211
noncomputable abbrev block_0x40402e : Nat := 212
noncomputable abbrev block_0x404048 : Nat := 213
noncomputable abbrev block_0x404051 : Nat := 214
noncomputable abbrev block_0x40405c : Nat := 215
noncomputable abbrev block_0x404065 : Nat := 216
noncomputable abbrev block_0x40407e : Nat := 217
noncomputable abbrev block_0x404088 : Nat := 218
noncomputable abbrev block_0x404090 : Nat := 219
noncomputable abbrev block_0x4040a5 : Nat := 220
noncomputable abbrev block_0x4040a9 : Nat := 221
noncomputable abbrev block_0x4040c0 : Nat := 222
noncomputable abbrev block_0x4040c2 : Nat := 223
noncomputable abbrev block_0x4040e5 : Nat := 224
noncomputable abbrev block_0x4040ea : Nat := 225
noncomputable abbrev block_0x4040ff : Nat := 226
noncomputable abbrev block_0x404124 : Nat := 227
noncomputable abbrev block_0x40416a : Nat := 228
noncomputable abbrev block_0x404175 : Nat := 229
noncomputable abbrev block_0x40417e : Nat := 230
noncomputable abbrev block_0x40419d : Nat := 231
noncomputable abbrev block_0x4041c8 : Nat := 232

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 233 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 233 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.forward
