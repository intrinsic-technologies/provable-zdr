/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.chat

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x41, 0x56, 0x4D, 0x89, 0xC6, 0x41, 0x55, 0x49, 0x89, 0xD5, 0x41, 0x54, 0x49, 0x89,
    0xCC, 0x55, 0x53, 0x44, 0x89, 0xCB, 0x48, 0x81, 0xEC, 0x18, 0x09, 0x00, 0x00, 0x48, 0x89, 0x7C,
    0x24, 0x18, 0xBF, 0x00, 0x12, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x20, 0x44, 0x89, 0x4C, 0x24,
    0x2C, 0xC7, 0x44, 0x24, 0x5C, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89,
    0x44, 0x24, 0x08, 0x85, 0xDB, 0x0F, 0x8E, 0xB8, 0x02, 0x00, 0x00, 0x4D, 0x85, 0xF6, 0x0F, 0x84,
    0xAA, 0x04, 0x00, 0x00, 0x48, 0x8D, 0x9C, 0x24, 0x90, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xF6, 0x48,
    0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F, 0x84, 0xC1, 0x05, 0x00, 0x00,
    0x48, 0x8D, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0x4C, 0x89, 0xE6, 0x48, 0x89, 0xC7, 0x48, 0x89,
    0x44, 0x24, 0x10, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x80, 0xBC, 0x24, 0x90, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0x85, 0x23, 0x05, 0x00, 0x00, 0xBA, 0x5D, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x84, 0x24, 0x90,
    0x04, 0x00, 0x00, 0x48, 0x8D, 0x74, 0x24, 0x60, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x66, 0x89, 0x54, 0x24, 0x70, 0x48, 0x8B, 0x54, 0x24, 0x10, 0x48, 0x89, 0xC7, 0x48, 0x89, 0x44,
    0x24, 0x30, 0x31, 0xC0, 0x48, 0x89, 0x74, 0x24, 0x38, 0x0F, 0x29, 0x44, 0x24, 0x60, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x4C, 0x8B, 0x74, 0x24, 0x08, 0x48, 0x8B, 0x74, 0x24, 0x30, 0x31, 0xC9, 0x31,
    0xDB, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x4C, 0x8D, 0x4C, 0x24, 0x5C, 0xBA, 0x01, 0x00, 0x00, 0x00,
    0x4D, 0x89, 0xF0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0xB4, 0x30, 0x41, 0x00, 0x31, 0xC0, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x64, 0x24, 0x5C, 0x45, 0x85, 0xE4, 0x7E, 0x08, 0x41, 0x8B,
    0x2E, 0xBB, 0x01, 0x00, 0x00, 0x00, 0x83, 0xFD, 0x02, 0x48, 0x8B, 0x7C, 0x24, 0x18, 0x89, 0xEE,
    0x41, 0x0F, 0x94, 0xC6, 0x31, 0xD2, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0x41,
    0x0F, 0x2E, 0x45, 0x10, 0x48, 0x89, 0xC6, 0x0F, 0x8A, 0x13, 0x02, 0x00, 0x00, 0x0F, 0x85, 0x0D,
    0x02, 0x00, 0x00, 0x41, 0x8B, 0x45, 0x00, 0xF3, 0x0F, 0x10, 0x06, 0xBA, 0x01, 0x00, 0x00, 0x00,
    0x45, 0x31, 0xFF, 0x83, 0xF8, 0x01, 0x0F, 0x8E, 0xC5, 0x04, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00,
    0xF3, 0x0F, 0x10, 0x0C, 0x96, 0x0F, 0x2F, 0xC8, 0xF3, 0x0F, 0x5F, 0xC8, 0x44, 0x0F, 0x47, 0xFA,
    0x48, 0x83, 0xC2, 0x01, 0x0F, 0x28, 0xC1, 0x48, 0x39, 0xD0, 0x75, 0xE4, 0x44, 0x39, 0xE3, 0x0F,
    0x8C, 0xDF, 0x01, 0x00, 0x00, 0x41, 0x83, 0xFF, 0x02, 0x0F, 0x85, 0x89, 0x02, 0x00, 0x00, 0xBF,
    0x0A, 0x00, 0x00, 0x00, 0x41, 0xBF, 0x02, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83,
    0x7C, 0x24, 0x2C, 0x01, 0x0F, 0x84, 0x59, 0x01, 0x00, 0x00, 0xBD, 0x01, 0x00, 0x00, 0x00, 0x45,
    0x84, 0xF6, 0x0F, 0x84, 0xA3, 0x00, 0x00, 0x00, 0xBE, 0xC0, 0x30, 0x41, 0x00, 0xBF, 0x9D, 0x30,
    0x41, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x10, 0xBE, 0x00,
    0x02, 0x00, 0x00, 0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x85, 0xC0, 0x74, 0x16, 0x48, 0x8B, 0x5C, 0x24, 0x10, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x85, 0xC0, 0x0F, 0x85, 0xA6, 0x02, 0x00, 0x00, 0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48,
    0x8B, 0x54, 0x24, 0x10, 0xB8, 0x5D, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x8B, 0x74, 0x24, 0x38, 0x66, 0x89, 0x44, 0x24, 0x70, 0x31, 0xC0, 0x48, 0x89, 0xDF,
    0x0F, 0x29, 0x44, 0x24, 0x60, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x44, 0x24, 0x08, 0x48,
    0x89, 0xDE, 0x31, 0xC9, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x4C, 0x8D, 0x4C, 0x24, 0x5C, 0xBA, 0x01,
    0x00, 0x00, 0x00, 0x31, 0xDB, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0xB4, 0x30, 0x41, 0x00, 0x31,
    0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x64, 0x24, 0x5C, 0x44, 0x39, 0xE3, 0x7D, 0x0F,
    0x48, 0x8B, 0x4C, 0x24, 0x08, 0x48, 0x63, 0xC3, 0x83, 0xC3, 0x01, 0x44, 0x8B, 0x3C, 0x81, 0x48,
    0x8B, 0x7C, 0x24, 0x18, 0x41, 0x83, 0xFF, 0x02, 0x89, 0xEA, 0x44, 0x89, 0xFE, 0x41, 0x0F, 0x94,
    0xC6, 0x83, 0xC5, 0x01, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xD2, 0x41, 0x0F, 0x2E,
    0x55, 0x10, 0x48, 0x89, 0xC6, 0x0F, 0x8A, 0x95, 0x00, 0x00, 0x00, 0x0F, 0x85, 0x8F, 0x00, 0x00,
    0x00, 0x41, 0x8B, 0x45, 0x00, 0xF3, 0x0F, 0x10, 0x06, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x31, 0xC9,
    0x83, 0xF8, 0x01, 0x0F, 0x8E, 0xF4, 0x02, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0xF3, 0x0F, 0x10, 0x0C, 0x96, 0x0F, 0x2F, 0xC8, 0xF3, 0x0F, 0x5F, 0xC8, 0x0F, 0x47, 0xCA, 0x48,
    0x83, 0xC2, 0x01, 0x0F, 0x28, 0xC1, 0x48, 0x39, 0xD0, 0x75, 0xE5, 0x41, 0x39, 0xDC, 0x7F, 0x5F,
    0x83, 0xF9, 0x02, 0x0F, 0x85, 0x8F, 0x00, 0x00, 0x00, 0xBF, 0x0A, 0x00, 0x00, 0x00, 0x41, 0xBF,
    0x02, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x39, 0x6C, 0x24, 0x2C, 0x0F, 0x85, 0xAC,
    0xFE, 0xFF, 0xFF, 0xBF, 0x0A, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C,
    0x24, 0x08, 0x48, 0x81, 0xC4, 0x18, 0x09, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0xE9, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xC1, 0x41, 0x39, 0xDC, 0x7E, 0xA1, 0x41,
    0x89, 0xCF, 0x83, 0xF9, 0x02, 0x74, 0xA2, 0xEB, 0xB0, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC7, 0x44, 0x39, 0xE3, 0x0F, 0x8D,
    0x21, 0xFE, 0xFF, 0xFF, 0x41, 0x83, 0xFF, 0x02, 0x0F, 0x84, 0x21, 0xFE, 0xFF, 0xFF, 0xE9, 0x2C,
    0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x48, 0x63, 0xC1, 0x48, 0xC1, 0xE0, 0x03, 0x48,
    0x8B, 0x7C, 0x24, 0x20, 0x48, 0x8B, 0x17, 0x48, 0x8B, 0x3C, 0x02, 0x41, 0x83, 0xFF, 0x01, 0x0F,
    0x84, 0xCB, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x54, 0x24, 0x38, 0x31, 0xC0, 0xBE, 0x77, 0x30, 0x41,
    0x00, 0x89, 0x4C, 0x24, 0x40, 0x48, 0x89, 0x7C, 0x24, 0x48, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B,
    0x4C, 0x24, 0x40, 0x83, 0xF8, 0x01, 0x0F, 0x84, 0xD9, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24,
    0x48, 0x48, 0x85, 0xFF, 0x74, 0x34, 0x0F, 0xB6, 0x07, 0x84, 0xC0, 0x74, 0x2D, 0x80, 0x7F, 0x01,
    0x00, 0x75, 0x10, 0x8D, 0x50, 0xE0, 0x83, 0xFA, 0x5E, 0x76, 0x08, 0x83, 0xE8, 0x09, 0x83, 0xF8,
    0x04, 0x77, 0x17, 0x48, 0x89, 0xFE, 0x31, 0xC0, 0xBF, 0x9D, 0x30, 0x41, 0x00, 0x89, 0x4C, 0x24,
    0x40, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x4C, 0x24, 0x40, 0x48, 0x8B, 0x3D]

noncomputable def bytes1 : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0x89, 0x4C, 0x24, 0x40, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x7C,
    0x24, 0x40, 0xE9, 0xE5, 0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x40, 0x00, 0x49, 0x63, 0xC7, 0x48, 0xC1,
    0xE0, 0x03, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x48, 0x8B, 0x17, 0x48, 0x8B, 0x0C, 0x02, 0x83, 0xFD,
    0x01, 0x0F, 0x84, 0x82, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x54, 0x24, 0x38, 0x31, 0xC0, 0xBE, 0x77,
    0x30, 0x41, 0x00, 0x48, 0x89, 0xCF, 0x48, 0x89, 0x4C, 0x24, 0x40, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x83, 0xF8, 0x01, 0x0F, 0x84, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x40, 0x48, 0x85,
    0xC9, 0x74, 0x2C, 0x0F, 0xB6, 0x01, 0x84, 0xC0, 0x74, 0x25, 0x80, 0x79, 0x01, 0x00, 0x75, 0x10,
    0x8D, 0x50, 0xE0, 0x83, 0xFA, 0x5E, 0x76, 0x08, 0x83, 0xE8, 0x09, 0x83, 0xF8, 0x04, 0x77, 0x0F,
    0x48, 0x89, 0xCE, 0xBF, 0x9D, 0x30, 0x41, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x02, 0xFD, 0xFF, 0xFF,
    0x0F, 0x1F, 0x00, 0x48, 0x8D, 0x44, 0x03, 0xFF, 0x80, 0x38, 0x0A, 0x0F, 0x85, 0x4C, 0xFD, 0xFF,
    0xFF, 0xC6, 0x00, 0x00, 0xE9, 0x44, 0xFD, 0xFF, 0xFF, 0x80, 0x39, 0x20, 0x0F, 0x84, 0x59, 0x01,
    0x00, 0x00, 0x48, 0x8B, 0x54, 0x24, 0x38, 0x48, 0x89, 0xCF, 0x31, 0xC0, 0xBE, 0x77, 0x30, 0x41,
    0x00, 0x48, 0x89, 0x4C, 0x24, 0x40, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x40,
    0x83, 0xF8, 0x01, 0x0F, 0x85, 0x7A, 0xFF, 0xFF, 0xFF, 0x0F, 0xB6, 0x44, 0x24, 0x60, 0x48, 0x8B,
    0x4C, 0x24, 0x20, 0x01, 0xC0, 0x48, 0x98, 0x48, 0x8D, 0x4C, 0x01, 0x20, 0xE9, 0x62, 0xFF, 0xFF,
    0xFF, 0xBE, 0xD8, 0x31, 0x41, 0x00, 0xBF, 0x9D, 0x30, 0x41, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x8D, 0x9C, 0x24, 0x90, 0x00, 0x00, 0x00, 0xBE, 0x00, 0x02, 0x00, 0x00, 0x48,
    0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85,
    0xC0, 0x0F, 0x84, 0x33, 0xFB, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x85, 0xC0, 0x0F, 0x84, 0x22, 0xFB, 0xFF, 0xFF, 0x48, 0x8D, 0x44, 0x03, 0xFF, 0x80, 0x38, 0x0A,
    0x0F, 0x85, 0x14, 0xFB, 0xFF, 0xFF, 0xC6, 0x00, 0x00, 0xE9, 0x0C, 0xFB, 0xFF, 0xFF, 0x0F, 0x1F,
    0x44, 0x00, 0x00, 0x80, 0x3F, 0x20, 0x89, 0x4C, 0x24, 0x48, 0x75, 0x04, 0x48, 0x83, 0xC7, 0x01,
    0x48, 0x8B, 0x54, 0x24, 0x38, 0x31, 0xC0, 0xBE, 0x77, 0x30, 0x41, 0x00, 0x48, 0x89, 0x7C, 0x24,
    0x40, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x40, 0x8B, 0x4C, 0x24, 0x48, 0x83,
    0xF8, 0x01, 0x0F, 0x85, 0x31, 0xFE, 0xFF, 0xFF, 0x0F, 0xB6, 0x44, 0x24, 0x60, 0x48, 0x8B, 0x7C,
    0x24, 0x20, 0x01, 0xC0, 0x48, 0x98, 0x48, 0x8D, 0x7C, 0x07, 0x20, 0xE9, 0x19, 0xFE, 0xFF, 0xFF,
    0x41, 0x39, 0xDC, 0x7F, 0x5E, 0x31, 0xC0, 0xE9, 0xC6, 0xFD, 0xFF, 0xFF, 0x66, 0x0F, 0x6F, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x10, 0x48, 0x8D, 0x74, 0x24, 0x60, 0x48, 0x89,
    0xDA, 0x48, 0xB8, 0x5B, 0x2F, 0x49, 0x4E, 0x53, 0x54, 0x5D, 0x00, 0x48, 0x89, 0x74, 0x24, 0x38,
    0x0F, 0x29, 0x44, 0x24, 0x60, 0x66, 0x0F, 0x6F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x29, 0x44,
    0x24, 0x70, 0x48, 0x89, 0x44, 0x24, 0x7F, 0x48, 0x8D, 0x84, 0x24, 0x90, 0x04, 0x00, 0x00, 0x48,
    0x89, 0x44, 0x24, 0x30, 0x48, 0x89, 0xC7, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xC3,
    0xFA, 0xFF, 0xFF, 0x45, 0x31, 0xFF, 0xE9, 0xE1, 0xFC, 0xFF, 0xFF, 0x48, 0x83, 0xC1, 0x01, 0xE9,
    0x9E, 0xFE, 0xFF, 0xFF, 0x44, 0x39, 0xE3, 0x0F, 0x8C, 0x75, 0xFB, 0xFF, 0xFF, 0x31, 0xC0, 0xE9,
    0xEE, 0xFD, 0xFF, 0xFF, 0xBE, 0xC0, 0x30, 0x41, 0x00, 0xBF, 0x9D, 0x30, 0x41, 0x00, 0x31, 0xC0,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x84, 0x24, 0x90, 0x02, 0x00, 0x00, 0xBE, 0x00, 0x02,
    0x00, 0x00, 0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC7, 0x48, 0x89, 0x44, 0x24,
    0x10, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0x1C, 0xFA, 0xFF, 0xFF, 0x4C,
    0x8B, 0x74, 0x24, 0x10, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F,
    0x84, 0x06, 0xFA, 0xFF, 0xFF, 0x49, 0x8D, 0x44, 0x06, 0xFF, 0x80, 0x38, 0x0A, 0x0F, 0x85, 0xF8,
    0xF9, 0xFF, 0xFF, 0xC6, 0x00, 0x00, 0xE9, 0xF0, 0xF9, 0xFF, 0xFF]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1].flatten
  instrs := [(0x0, 2), (0x2, 2), (0x4, 3), (0x7, 2), (0x9, 3), (0xc, 2), (0xe, 3), (0x11, 1),
    (0x12, 1), (0x13, 3), (0x16, 7), (0x1d, 5), (0x22, 5), (0x27, 5), (0x2c, 5), (0x31, 8),
    (0x39, 5), (0x3e, 5), (0x43, 2), (0x45, 6), (0x4b, 3), (0x4e, 6), (0x54, 8), (0x5c, 3),
    (0x5f, 3), (0x62, 5), (0x67, 3), (0x6a, 6), (0x70, 8), (0x78, 3), (0x7b, 3), (0x7e, 5),
    (0x83, 5), (0x88, 8), (0x90, 6), (0x96, 5), (0x9b, 8), (0xa3, 5), (0xa8, 8), (0xb0, 5),
    (0xb5, 5), (0xba, 3), (0xbd, 5), (0xc2, 2), (0xc4, 5), (0xc9, 5), (0xce, 5), (0xd3, 5),
    (0xd8, 5), (0xdd, 2), (0xdf, 2), (0xe1, 5), (0xe6, 5), (0xeb, 5), (0xf0, 3), (0xf3, 5),
    (0xf8, 5), (0xfd, 2), (0xff, 5), (0x104, 5), (0x109, 3), (0x10c, 2), (0x10e, 3), (0x111, 5),
    (0x116, 3), (0x119, 5), (0x11e, 2), (0x120, 4), (0x124, 2), (0x126, 5), (0x12b, 4), (0x12f, 5),
    (0x134, 3), (0x137, 6), (0x13d, 6), (0x143, 4), (0x147, 4), (0x14b, 5), (0x150, 3), (0x153, 3),
    (0x156, 6), (0x15c, 4), (0x160, 5), (0x165, 3), (0x168, 4), (0x16c, 4), (0x170, 4), (0x174, 3),
    (0x177, 3), (0x17a, 2), (0x17c, 3), (0x17f, 6), (0x185, 4), (0x189, 6), (0x18f, 5), (0x194, 6),
    (0x19a, 5), (0x19f, 5), (0x1a4, 6), (0x1aa, 5), (0x1af, 3), (0x1b2, 6), (0x1b8, 5), (0x1bd, 5),
    (0x1c2, 2), (0x1c4, 5), (0x1c9, 5), (0x1ce, 5), (0x1d3, 7), (0x1da, 5), (0x1df, 3), (0x1e2, 2),
    (0x1e4, 5), (0x1e9, 3), (0x1ec, 5), (0x1f1, 3), (0x1f4, 6), (0x1fa, 5), (0x1ff, 5), (0x204, 5),
    (0x209, 8), (0x211, 5), (0x216, 5), (0x21b, 2), (0x21d, 3), (0x220, 5), (0x225, 5), (0x22a, 5),
    (0x22f, 3), (0x232, 2), (0x234, 5), (0x239, 5), (0x23e, 5), (0x243, 2), (0x245, 5), (0x24a, 5),
    (0x24f, 2), (0x251, 5), (0x256, 5), (0x25b, 3), (0x25e, 2), (0x260, 5), (0x265, 3), (0x268, 3),
    (0x26b, 4), (0x26f, 5), (0x274, 4), (0x278, 2), (0x27a, 3), (0x27d, 4), (0x281, 3), (0x284, 5),
    (0x289, 4), (0x28d, 5), (0x292, 3), (0x295, 6), (0x29b, 6), (0x2a1, 4), (0x2a5, 4), (0x2a9, 5),
    (0x2ae, 2), (0x2b0, 3), (0x2b3, 6), (0x2b9, 7), (0x2c0, 5), (0x2c5, 3), (0x2c8, 4), (0x2cc, 3),
    (0x2cf, 4), (0x2d3, 3), (0x2d6, 3), (0x2d9, 2), (0x2db, 3), (0x2de, 2), (0x2e0, 3), (0x2e3, 6),
    (0x2e9, 5), (0x2ee, 6), (0x2f4, 5), (0x2f9, 4), (0x2fd, 6), (0x303, 5), (0x308, 5), (0x30d, 5),
    (0x312, 7), (0x319, 1), (0x31a, 1), (0x31b, 2), (0x31d, 2), (0x31f, 2), (0x321, 2), (0x323, 5),
    (0x330, 3), (0x333, 5), (0x338, 2), (0x33a, 3), (0x33d, 2), (0x33f, 3), (0x342, 3), (0x345, 2),
    (0x347, 2), (0x350, 3), (0x353, 5), (0x358, 3), (0x35b, 3), (0x35e, 6), (0x364, 4), (0x368, 6),
    (0x36e, 5), (0x378, 3), (0x37b, 4), (0x37f, 5), (0x384, 3), (0x387, 4), (0x38b, 4), (0x38f, 6),
    (0x395, 5), (0x39a, 2), (0x39c, 5), (0x3a1, 4), (0x3a5, 5), (0x3aa, 5), (0x3af, 4), (0x3b3, 3),
    (0x3b6, 6), (0x3bc, 5), (0x3c1, 3), (0x3c4, 2), (0x3c6, 3), (0x3c9, 2), (0x3cb, 2), (0x3cd, 4),
    (0x3d1, 2), (0x3d3, 3), (0x3d6, 3), (0x3d9, 2), (0x3db, 3), (0x3de, 3), (0x3e1, 2), (0x3e3, 3),
    (0x3e6, 2), (0x3e8, 5), (0x3ed, 4), (0x3f1, 5), (0x3f6, 4), (0x3fa, 7), (0x401, 4), (0x405, 5),
    (0x40a, 5), (0x40f, 5), (0x418, 3), (0x41b, 4), (0x41f, 5), (0x424, 3), (0x427, 4), (0x42b, 3),
    (0x42e, 6), (0x434, 5), (0x439, 2), (0x43b, 5), (0x440, 3), (0x443, 5), (0x448, 5), (0x44d, 3),
    (0x450, 6), (0x456, 5), (0x45b, 3), (0x45e, 2), (0x460, 3), (0x463, 2), (0x465, 2), (0x467, 4),
    (0x46b, 2), (0x46d, 3), (0x470, 3), (0x473, 2), (0x475, 3), (0x478, 3), (0x47b, 2), (0x47d, 3),
    (0x480, 5), (0x485, 2), (0x487, 5), (0x48c, 7), (0x493, 5), (0x498, 5), (0x4a0, 5), (0x4a5, 3),
    (0x4a8, 6), (0x4ae, 3), (0x4b1, 5), (0x4b6, 3), (0x4b9, 6), (0x4bf, 5), (0x4c4, 3), (0x4c7, 2),
    (0x4c9, 5), (0x4ce, 5), (0x4d3, 5), (0x4d8, 5), (0x4dd, 3), (0x4e0, 6), (0x4e6, 5), (0x4eb, 5),
    (0x4f0, 2), (0x4f2, 2), (0x4f4, 5), (0x4f9, 5), (0x4fe, 5), (0x503, 5), (0x508, 2), (0x50a, 5),
    (0x50f, 8), (0x517, 5), (0x51c, 7), (0x523, 3), (0x526, 5), (0x52b, 3), (0x52e, 6), (0x534, 3),
    (0x537, 5), (0x53c, 3), (0x53f, 6), (0x545, 5), (0x54a, 3), (0x54d, 6), (0x553, 3), (0x556, 5),
    (0x560, 3), (0x563, 4), (0x567, 2), (0x569, 4), (0x56d, 5), (0x572, 2), (0x574, 5), (0x579, 5),
    (0x57e, 5), (0x583, 5), (0x588, 4), (0x58c, 3), (0x58f, 6), (0x595, 5), (0x59a, 5), (0x59f, 2),
    (0x5a1, 2), (0x5a3, 5), (0x5a8, 5), (0x5ad, 3), (0x5b0, 2), (0x5b2, 2), (0x5b4, 5), (0x5b9, 8),
    (0x5c1, 5), (0x5c6, 5), (0x5cb, 3), (0x5ce, 10), (0x5d8, 5), (0x5dd, 5), (0x5e2, 8), (0x5ea, 5),
    (0x5ef, 5), (0x5f4, 8), (0x5fc, 5), (0x601, 3), (0x604, 2), (0x606, 5), (0x60b, 5), (0x610, 3),
    (0x613, 5), (0x618, 4), (0x61c, 5), (0x621, 3), (0x624, 6), (0x62a, 2), (0x62c, 5), (0x631, 5),
    (0x636, 5), (0x63b, 2), (0x63d, 5), (0x642, 8), (0x64a, 5), (0x64f, 7), (0x656, 3), (0x659, 5),
    (0x65e, 5), (0x663, 3), (0x666, 6), (0x66c, 5), (0x671, 3), (0x674, 5), (0x679, 3), (0x67c, 6),
    (0x682, 5), (0x687, 3), (0x68a, 6), (0x690, 3), (0x693, 5)]
  relocs := [⟨0x3a, .plt32, "malloc", (-4)⟩, ⟨0x63, .plt32, "strcpy", (-4)⟩,
    ⟨0x84, .plt32, "strcpy", (-4)⟩, ⟨0xac, .pc32, ".rodata", 1740⟩, ⟨0xcf, .plt32, "sprintf", (-4)⟩,
    ⟨0xf4, .plt32, "encode", (-4)⟩, ⟨0x100, .plt32, "printf", (-4)⟩,
    ⟨0x127, .plt32, "forward", (-4)⟩, ⟨0x19b, .plt32, "putchar", (-4)⟩,
    ⟨0x1c5, .plt32, "printf", (-4)⟩, ⟨0x1d6, .pc32, "stdin", (-4)⟩, ⟨0x1db, .plt32, "fgets", (-4)⟩,
    ⟨0x1ed, .plt32, "strlen", (-4)⟩, ⟨0x20d, .pc32, ".rodata", 1740⟩,
    ⟨0x226, .plt32, "sprintf", (-4)⟩, ⟨0x246, .plt32, "encode", (-4)⟩,
    ⟨0x252, .plt32, "printf", (-4)⟩, ⟨0x285, .plt32, "forward", (-4)⟩,
    ⟨0x2f5, .plt32, "putchar", (-4)⟩, ⟨0x309, .plt32, "putchar", (-4)⟩,
    ⟨0x324, .plt32, "free", (-4)⟩, ⟨0x334, .plt32, "sample.part.0", (-4)⟩,
    ⟨0x354, .plt32, "sample.part.0", (-4)⟩, ⟨0x3ab, .plt32, "sscanf", (-4)⟩,
    ⟨0x3f2, .plt32, "printf", (-4)⟩, ⟨0x3fd, .pc32, "stdout", (-4)⟩,
    ⟨0x406, .plt32, "fflush", (-4)⟩, ⟨0x449, .plt32, "sscanf", (-4)⟩,
    ⟨0x488, .plt32, "printf", (-4)⟩, ⟨0x48f, .pc32, "stdout", (-4)⟩,
    ⟨0x494, .plt32, "fflush", (-4)⟩, ⟨0x4d4, .plt32, "sscanf", (-4)⟩,
    ⟨0x50b, .plt32, "printf", (-4)⟩, ⟨0x51f, .pc32, "stdin", (-4)⟩, ⟨0x527, .plt32, "fgets", (-4)⟩,
    ⟨0x538, .plt32, "strlen", (-4)⟩, ⟨0x57f, .plt32, "sscanf", (-4)⟩,
    ⟨0x5bd, .pc32, ".rodata", 1708⟩, ⟨0x5e6, .pc32, ".rodata", 1724⟩,
    ⟨0x607, .plt32, "sprintf", (-4)⟩, ⟨0x63e, .plt32, "printf", (-4)⟩,
    ⟨0x652, .pc32, "stdin", (-4)⟩, ⟨0x65f, .plt32, "fgets", (-4)⟩, ⟨0x675, .plt32, "strlen", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0x11 (.node 0x31 (.node 0x7e (.node 0x111
    (.node 0x22a (.node 0x42b .nil .nil) (.node 0x659 .nil .nil)) (.node 0x323
    (.node 0x534 .nil .nil) .nil)) (.node 0x194 (.node 0x2a9 (.node 0x4a5 .nil .nil) .nil)
    (.node 0x3b3 (.node 0x5b9 .nil .nil) .nil))) (.node 0xd3 (.node 0x153 (.node 0x268
    (.node 0x467 .nil .nil) .nil) (.node 0x368 (.node 0x579 .nil .nil) .nil)) (.node 0x1e2
    (.node 0x2e3 (.node 0x4eb .nil .nil) .nil) (.node 0x3e3 (.node 0x610 .nil .nil) .nil))))
    (.node 0x5c (.node 0xb0 (.node 0x12f (.node 0x24a (.node 0x44d .nil .nil)
    (.node 0x67c .nil .nil)) (.node 0x345 (.node 0x556 .nil .nil) .nil)) (.node 0x1bd (.node 0x2cc
    (.node 0x4c7 .nil .nil) .nil) (.node 0x3cd (.node 0x5ea .nil .nil) .nil))) (.node 0xf3
    (.node 0x174 (.node 0x284 (.node 0x47d .nil .nil) .nil) (.node 0x38f
    (.node 0x59f .nil .nil) .nil)) (.node 0x204 (.node 0x30d (.node 0x50a .nil .nil) .nil)
    (.node 0x405 (.node 0x631 .nil .nil) .nil))))) (.node 0x1d (.node 0x45 (.node 0x96
    (.node 0x120 (.node 0x239 (.node 0x43b .nil .nil) (.node 0x66c .nil .nil)) (.node 0x33a
    (.node 0x545 .nil .nil) .nil)) (.node 0x1aa (.node 0x2b9 (.node 0x4b6 .nil .nil) .nil)
    (.node 0x3c4 (.node 0x5ce .nil .nil) .nil))) (.node 0xe1 (.node 0x165 (.node 0x278
    (.node 0x473 .nil .nil) .nil) (.node 0x37f (.node 0x58c .nil .nil) .nil)) (.node 0x1f1
    (.node 0x2f9 (.node 0x4f9 .nil .nil) .nil) (.node 0x3f1 (.node 0x621 .nil .nil) .nil))))
    (.node 0x6a (.node 0xc2 (.node 0x143 (.node 0x25b (.node 0x45e .nil .nil)
    (.node 0x690 .nil .nil)) (.node 0x358 (.node 0x569 .nil .nil) .nil)) (.node 0x1ce (.node 0x2d9
    (.node 0x4d8 .nil .nil) .nil) (.node 0x3d9 (.node 0x601 .nil .nil) .nil))) (.node 0x104
    (.node 0x17f (.node 0x295 (.node 0x48c .nil .nil) .nil) (.node 0x3a1
    (.node 0x5ad .nil .nil) .nil)) (.node 0x21b (.node 0x31b (.node 0x523 .nil .nil) .nil)
    (.node 0x41b (.node 0x642 .nil .nil) .nil)))))) (.node 0xc (.node 0x13 (.node 0x3e (.node 0x88
    (.node 0x119 (.node 0x232 (.node 0x434 .nil .nil) (.node 0x663 .nil .nil)) (.node 0x333
    (.node 0x53c .nil .nil) .nil)) (.node 0x19f (.node 0x2b0 (.node 0x4ae .nil .nil) .nil)
    (.node 0x3bc (.node 0x5c6 .nil .nil) .nil))) (.node 0xdd (.node 0x15c (.node 0x26f
    (.node 0x46d .nil .nil) .nil) (.node 0x378 (.node 0x583 .nil .nil) .nil)) (.node 0x1e9
    (.node 0x2ee (.node 0x4f2 .nil .nil) .nil) (.node 0x3e8 (.node 0x618 .nil .nil) .nil))))
    (.node 0x62 (.node 0xba (.node 0x137 (.node 0x251 (.node 0x456 .nil .nil)
    (.node 0x687 .nil .nil)) (.node 0x350 (.node 0x563 .nil .nil) .nil)) (.node 0x1c4 (.node 0x2d3
    (.node 0x4ce .nil .nil) .nil) (.node 0x3d3 (.node 0x5f4 .nil .nil) .nil))) (.node 0xfd
    (.node 0x17a (.node 0x28d (.node 0x485 .nil .nil) .nil) (.node 0x39a
    (.node 0x5a3 .nil .nil) .nil)) (.node 0x211 (.node 0x319 (.node 0x517 .nil .nil) .nil)
    (.node 0x40f (.node 0x63b .nil .nil) .nil))))) (.node 0x27 (.node 0x4e (.node 0xa3
    (.node 0x126 (.node 0x243 (.node 0x443 .nil .nil) (.node 0x674 .nil .nil)) (.node 0x33f
    (.node 0x54d .nil .nil) .nil)) (.node 0x1b2 (.node 0x2c5 (.node 0x4bf .nil .nil) .nil)
    (.node 0x3c9 (.node 0x5dd .nil .nil) .nil))) (.node 0xeb (.node 0x16c (.node 0x27d
    (.node 0x478 .nil .nil) .nil) (.node 0x387 (.node 0x595 .nil .nil) .nil)) (.node 0x1fa
    (.node 0x303 (.node 0x503 .nil .nil) .nil) (.node 0x3fa (.node 0x62a .nil .nil) .nil))))
    (.node 0x78 (.node 0xc9 (.node 0x14b (.node 0x260 (.node 0x463 .nil .nil) .nil) (.node 0x35e
    (.node 0x572 .nil .nil) .nil)) (.node 0x1da (.node 0x2de (.node 0x4e0 .nil .nil) .nil)
    (.node 0x3de (.node 0x606 .nil .nil) .nil))) (.node 0x10c (.node 0x189 (.node 0x2a1
    (.node 0x498 .nil .nil) .nil) (.node 0x3aa (.node 0x5b2 .nil .nil) .nil)) (.node 0x220
    (.node 0x31f (.node 0x52b .nil .nil) .nil) (.node 0x424 (.node 0x64f .nil .nil) .nil)))))))
    (.node 0x4 (.node 0x9 (.node 0x12 (.node 0x39 (.node 0x83 (.node 0x116 (.node 0x22f
    (.node 0x42e .nil .nil) (.node 0x65e .nil .nil)) (.node 0x330 (.node 0x537 .nil .nil) .nil))
    (.node 0x19a (.node 0x2ae (.node 0x4a8 .nil .nil) .nil) (.node 0x3b6
    (.node 0x5c1 .nil .nil) .nil))) (.node 0xd8 (.node 0x156 (.node 0x26b
    (.node 0x46b .nil .nil) .nil) (.node 0x36e (.node 0x57e .nil .nil) .nil)) (.node 0x1e4
    (.node 0x2e9 (.node 0x4f0 .nil .nil) .nil) (.node 0x3e6 (.node 0x613 .nil .nil) .nil))))
    (.node 0x5f (.node 0xb5 (.node 0x134 (.node 0x24f (.node 0x450 .nil .nil)
    (.node 0x682 .nil .nil)) (.node 0x347 (.node 0x560 .nil .nil) .nil)) (.node 0x1c2 (.node 0x2cf
    (.node 0x4c9 .nil .nil) .nil) (.node 0x3d1 (.node 0x5ef .nil .nil) .nil))) (.node 0xf8
    (.node 0x177 (.node 0x289 (.node 0x480 .nil .nil) .nil) (.node 0x395
    (.node 0x5a1 .nil .nil) .nil)) (.node 0x209 (.node 0x312 (.node 0x50f .nil .nil) .nil)
    (.node 0x40a (.node 0x636 .nil .nil) .nil))))) (.node 0x22 (.node 0x4b (.node 0x9b
    (.node 0x124 (.node 0x23e (.node 0x440 .nil .nil) (.node 0x671 .nil .nil)) (.node 0x33d
    (.node 0x54a .nil .nil) .nil)) (.node 0x1af (.node 0x2c0 (.node 0x4b9 .nil .nil) .nil)
    (.node 0x3c6 (.node 0x5d8 .nil .nil) .nil))) (.node 0xe6 (.node 0x168 (.node 0x27a
    (.node 0x475 .nil .nil) .nil) (.node 0x384 (.node 0x58f .nil .nil) .nil)) (.node 0x1f4
    (.node 0x2fd (.node 0x4fe .nil .nil) .nil) (.node 0x3f6 (.node 0x624 .nil .nil) .nil))))
    (.node 0x70 (.node 0xc4 (.node 0x147 (.node 0x25e (.node 0x460 .nil .nil)
    (.node 0x693 .nil .nil)) (.node 0x35b (.node 0x56d .nil .nil) .nil)) (.node 0x1d3 (.node 0x2db
    (.node 0x4dd .nil .nil) .nil) (.node 0x3db (.node 0x604 .nil .nil) .nil))) (.node 0x109
    (.node 0x185 (.node 0x29b (.node 0x493 .nil .nil) .nil) (.node 0x3a5
    (.node 0x5b0 .nil .nil) .nil)) (.node 0x21d (.node 0x31d (.node 0x526 .nil .nil) .nil)
    (.node 0x41f (.node 0x64a .nil .nil) .nil)))))) (.node 0xe (.node 0x16 (.node 0x43 (.node 0x90
    (.node 0x11e (.node 0x234 (.node 0x439 .nil .nil) (.node 0x666 .nil .nil)) (.node 0x338
    (.node 0x53f .nil .nil) .nil)) (.node 0x1a4 (.node 0x2b3 (.node 0x4b1 .nil .nil) .nil)
    (.node 0x3c1 (.node 0x5cb .nil .nil) .nil))) (.node 0xdf (.node 0x160 (.node 0x274
    (.node 0x470 .nil .nil) .nil) (.node 0x37b (.node 0x588 .nil .nil) .nil)) (.node 0x1ec
    (.node 0x2f4 (.node 0x4f4 .nil .nil) .nil) (.node 0x3ed (.node 0x61c .nil .nil) .nil))))
    (.node 0x67 (.node 0xbd (.node 0x13d (.node 0x256 (.node 0x45b .nil .nil)
    (.node 0x68a .nil .nil)) (.node 0x353 (.node 0x567 .nil .nil) .nil)) (.node 0x1c9 (.node 0x2d6
    (.node 0x4d3 .nil .nil) .nil) (.node 0x3d6 (.node 0x5fc .nil .nil) .nil))) (.node 0xff
    (.node 0x17c (.node 0x292 (.node 0x487 .nil .nil) .nil) (.node 0x39c
    (.node 0x5a8 .nil .nil) .nil)) (.node 0x216 (.node 0x31a (.node 0x51c .nil .nil) .nil)
    (.node 0x418 (.node 0x63d .nil .nil) .nil))))) (.node 0x2c (.node 0x54 (.node 0xa8
    (.node 0x12b (.node 0x245 (.node 0x448 .nil .nil) (.node 0x679 .nil .nil)) (.node 0x342
    (.node 0x553 .nil .nil) .nil)) (.node 0x1b8 (.node 0x2c8 (.node 0x4c4 .nil .nil) .nil)
    (.node 0x3cb (.node 0x5e2 .nil .nil) .nil))) (.node 0xf0 (.node 0x170 (.node 0x281
    (.node 0x47b .nil .nil) .nil) (.node 0x38b (.node 0x59a .nil .nil) .nil)) (.node 0x1ff
    (.node 0x308 (.node 0x508 .nil .nil) .nil) (.node 0x401 (.node 0x62c .nil .nil) .nil))))
    (.node 0x7b (.node 0xce (.node 0x150 (.node 0x265 (.node 0x465 .nil .nil) .nil) (.node 0x364
    (.node 0x574 .nil .nil) .nil)) (.node 0x1df (.node 0x2e0 (.node 0x4e6 .nil .nil) .nil)
    (.node 0x3e1 (.node 0x60b .nil .nil) .nil))) (.node 0x10e (.node 0x18f (.node 0x2a5
    (.node 0x4a0 .nil .nil) .nil) (.node 0x3af (.node 0x5b4 .nil .nil) .nil)) (.node 0x225
    (.node 0x321 (.node 0x52e .nil .nil) .nil) (.node 0x427 (.node 0x656 .nil .nil) .nil))))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x14 (.node 0x21 (.node 0x4a (.node 0x7f
    (.node 0xe9 .nil .nil) (.node 0x14b .nil .nil)) (.node 0xb7 (.node 0x11b .nil .nil)
    (.node 0x186 .nil .nil))) (.node 0x63 (.node 0x9d (.node 0x101 .nil .nil)
    (.node 0x16f .nil .nil)) (.node 0xd0 (.node 0x134 .nil .nil) .nil))) (.node 0x3b (.node 0x5a
    (.node 0x8d (.node 0xf5 .nil .nil) (.node 0x15b .nil .nil)) (.node 0xc8
    (.node 0x123 .nil .nil) .nil)) (.node 0x6e (.node 0xae (.node 0x10f .nil .nil)
    (.node 0x177 .nil .nil)) (.node 0xde (.node 0x141 .nil .nil) .nil)))) (.node 0x1a (.node 0x2f
    (.node 0x51 (.node 0x8a (.node 0xef .nil .nil) (.node 0x151 .nil .nil)) (.node 0xc2
    (.node 0x11e .nil .nil) (.node 0x18b .nil .nil))) (.node 0x66 (.node 0xa4
    (.node 0x109 .nil .nil) (.node 0x173 .nil .nil)) (.node 0xd3 (.node 0x13d .nil .nil) .nil)))
    (.node 0x40 (.node 0x5e (.node 0x98 (.node 0xfa .nil .nil) (.node 0x15f .nil .nil))
    (.node 0xcb (.node 0x12b .nil .nil) .nil)) (.node 0x73 (.node 0xb3 (.node 0x114 .nil .nil)
    (.node 0x181 .nil .nil)) (.node 0xe4 (.node 0x146 .nil .nil) .nil))))) (.node 0x11 (.node 0x16
    (.node 0x23 (.node 0x4b (.node 0x87 (.node 0xec .nil .nil) (.node 0x14c .nil .nil))
    (.node 0xc0 (.node 0x11d .nil .nil) (.node 0x188 .nil .nil))) (.node 0x64 (.node 0xa3
    (.node 0x107 .nil .nil) (.node 0x171 .nil .nil)) (.node 0xd1 (.node 0x138 .nil .nil) .nil)))
    (.node 0x3e (.node 0x5c (.node 0x91 (.node 0xf8 .nil .nil) (.node 0x15d .nil .nil))
    (.node 0xc9 (.node 0x125 .nil .nil) .nil)) (.node 0x70 (.node 0xb0 (.node 0x111 .nil .nil)
    (.node 0x17b .nil .nil)) (.node 0xe1 (.node 0x143 .nil .nil) .nil)))) (.node 0x1c (.node 0x38
    (.node 0x52 (.node 0x8b (.node 0xf4 .nil .nil) (.node 0x155 .nil .nil)) (.node 0xc5
    (.node 0x121 .nil .nil) .nil)) (.node 0x6a (.node 0xac (.node 0x10c .nil .nil)
    (.node 0x175 .nil .nil)) (.node 0xd8 (.node 0x13f .nil .nil) .nil))) (.node 0x46 (.node 0x61
    (.node 0x9c (.node 0xfc .nil .nil) (.node 0x16e .nil .nil)) (.node 0xce
    (.node 0x12e .nil .nil) .nil)) (.node 0x75 (.node 0xb5 (.node 0x117 .nil .nil)
    (.node 0x183 .nil .nil)) (.node 0xe7 (.node 0x148 .nil .nil) .nil))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 1, 2, 1, 1, 1, 3] (.node [2, 1] (.node [2, 1]
    (.node [1] (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 3, 1] .nil .nil) (.node [2] .nil .nil))
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 0] (.node [2, 3] .nil .nil) (.node [2, 1] .nil .nil)))
    (.node [2] (.node [2, 2, 2, 2, 4, 1] (.node [2, 2, 2, 2, 1, 3] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [0] (.node [2, 2, 2, 3] .nil .nil) .nil))) (.node [2, 4, 1]
    (.node [3, 1] (.node [2, 2, 2, 2] (.node [2, 1, 3] .nil .nil) (.node [4, 1] .nil .nil))
    (.node [0] (.node [2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2, 1]
    (.node [2, 1] .nil .nil) (.node [2, 2, 2, 3] .nil .nil)) (.node [2, 2, 1]
    (.node [2, 1] .nil .nil) .nil)))) (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [1]
    (.node [2] (.node [2, 2, 2, 1, 3] .nil .nil) (.node [2, 2, 2, 1] .nil .nil)) (.node [2, 4, 1]
    (.node [2, 2, 1] .nil .nil) (.node [1, 0] .nil .nil))) (.node [2, 2, 2, 3]
    (.node [2, 4, 3, 2, 2, 2, 2, 1] (.node [2, 2, 1] .nil .nil) (.node [3, 1] .nil .nil))
    (.node [2, 2, 2, 2, 1] (.node [2, 1] .nil .nil) .nil))) (.node [2, 2, 2, 2, 2, 3]
    (.node [2, 2, 3] (.node [2, 4, 2, 1] (.node [2, 2] .nil .nil)
    (.node [2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 3] .nil .nil)) (.node [2, 3, 1]
    (.node [2, 2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2, 1] (.node [2, 3, 1] .nil .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 1] (.node [1, 0] .nil .nil) .nil))))) (.node [1, 4, 1]
    (.node [2, 2, 2, 3] (.node [2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 1, 3] (.node [2, 2, 2, 2, 4, 1]
    (.node [2, 2, 3] (.node [2, 3, 1] .nil .nil) (.node [2, 2, 2, 1, 3] .nil .nil)) (.node [2, 3]
    (.node [0] .nil .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 1] (.node [1]
    (.node [2, 1] .nil .nil) (.node [2, 0] .nil .nil)) (.node [2, 2]
    (.node [2, 2, 2, 2, 3] .nil .nil) .nil))) (.node [2, 2] (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 2, 3] (.node [2, 0] .nil .nil) (.node [2, 0] .nil .nil)) (.node [2, 3]
    (.node [2, 2, 2, 2, 1, 3] .nil .nil) .nil)) (.node [2, 2, 3] (.node [2, 2, 3]
    (.node [2, 3, 1] .nil .nil) (.node [2, 2, 2, 2, 1, 3] .nil .nil)) (.node [2, 2, 1]
    (.node [2, 2, 1] .nil .nil) .nil)))) (.node [2, 2, 2, 1, 3] (.node [2, 2, 3]
    (.node [2, 4, 3, 2, 2, 2, 2, 1] (.node [3, 1] (.node [2] .nil .nil)
    (.node [2, 2, 2, 2, 2, 0] .nil .nil)) (.node [2, 2, 1] (.node [1, 0] .nil .nil) .nil))
    (.node [2, 2, 2, 3] (.node [4, 1] (.node [2, 2, 1] .nil .nil) (.node [2, 0] .nil .nil))
    (.node [2, 2, 2, 1, 1, 3] (.node [2, 3] .nil .nil) .nil))) (.node [2, 4, 2, 1] (.node [2, 1]
    (.node [1] (.node [2, 2, 2, 2, 1] .nil .nil) (.node [0] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 0] .nil .nil) .nil)) (.node [2, 2, 2, 2, 2, 1, 2, 2, 1, 3]
    (.node [2, 3] (.node [2, 2, 2, 3] .nil .nil) (.node [2, 2, 3] .nil .nil)) (.node [2, 1]
    (.node [2, 1, 1] .nil .nil) .nil))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0ff3f (.node 0x6dff81ff40ff3a
    (.node 0x6dff81ffc8ff7f (.node 0x6dff81ffc0fc39 (.node 0x6dff81ffc0fffb .nil .nil)
    (.node 0x6dff81ffc0ffba .nil .nil)) (.node 0x6dff81ffc00f57 (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ff40ff3b .nil .nil))) (.node 0x6dff81ffc0ff1f (.node 0x6dff81ff40ff78
    (.node 0x6dff81ffc0ff3a .nil .nil) (.node 0x6dff81ffc07f7f .nil .nil)) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff3e .nil .nil) .nil))) (.node 0x6dff81ffc0ef3b (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc07f38 (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3a .nil .nil) .nil)) (.node 0x6dff81ffc0ff77
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff3e .nil .nil))
    (.node 0x6dff81ffc0ff7d (.node 0x6dff81ffc0ff3f .nil .nil) .nil)))) (.node 0x6dff81ffc0ff3e
    (.node 0x6dff81ffc0bc31 (.node 0x6dff81fec0ff7f (.node 0x6dff81ffc0ef3b
    (.node 0x6dff81ffc0ffbe .nil .nil) (.node 0x6dff81ffc0ff7d .nil .nil)) (.node 0x6dff81ffc0ff7d
    (.node 0x6dff81ff40ff3b .nil .nil) (.node 0x6dff81ff40ff3b .nil .nil)))
    (.node 0x6dff81ffc0ff3e (.node 0x6dff81fec0ff7f (.node 0x6dff81ffc0ff7d .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil))) (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc07f7f
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff38 .nil .nil) (.node 0x6dff81ff40ff38 .nil .nil))
    (.node 0x6dff81ffc07f7f (.node 0x6dff81ffc0ff7d .nil .nil) .nil)) (.node 0x6dff81ff40ff3b
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff3f .nil .nil) .nil))))) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff37 (.node 0x6dff81ff40ff3a (.node 0x6dff81ff407f7a
    (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffba .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ff40ff3b .nil .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81fec0ff7f
    (.node 0x6dff81ffc0ff7d .nil .nil) (.node 0x6dff81ffc0ff3a .nil .nil)) (.node 0x6dff81ffc0ff3a
    (.node 0x6dff81ffc0ff33 .nil .nil) .nil))) (.node 0x6dff81ffc0ff13 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc07f7f .nil .nil) (.node 0x6dff81ffc0ff3a .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3a .nil .nil) .nil)) (.node 0x6dff81ffc0ff77
    (.node 0x6dff81ffc07f7f (.node 0x6dff81ffc0ff7b .nil .nil) (.node 0x6dff81ffc0ff3a .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3f .nil .nil) .nil)))) (.node 0x6dff81ffc0ff3e
    (.node 0x6dff81ffc0ff7e (.node 0x6dff81fec0ff7f (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0ff7d .nil .nil) (.node 0x6dff81ffc0ff7e .nil .nil)) (.node 0x6dff81ffc07f7f
    (.node 0x6dff81ff40ff33 .nil .nil) .nil)) (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7e .nil .nil) (.node 0x6dff81ffc0ff38 .nil .nil)) (.node 0x6dff81ffc0ffba
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc8ff7f (.node 0x6dff81ffc0ff39 .nil .nil) (.node 0x6dff81ffc0bc31 .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7c .nil .nil) .nil)) (.node 0x6dff81ff40ff32
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3e .nil .nil) (.node 0x6dff81ffc0bf7f .nil .nil))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffba .nil .nil) .nil))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 395) (ForAllInputs (DataStorePre (π.pc code 395) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 395) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 395) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 392) (leaR64Effect (π.pc code 392) 0 (.sib 14 (some 0) 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14, .gpr 0] []) (.reg (.gpr 0))) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (leaR64Effect (π.pc code 392) 0 (.sib 14 (some 0) 0 (.d8 0xff))) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 393) (cmpM8Imm8Effect (π.pc code 393) 3 (.base 0 .none) 0xa) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 393) (ForAllInputs (DataLoadPre (π.pc code 393) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 393) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 393) 3 (.base 0 .none) 0xa) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 113, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 390) (testR64R64Effect (π.pc code 390) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (testR64R64Effect (π.pc code 390) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 112, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 387) (movR64M64Effect (π.pc code 387) 14 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 387) (ForAllInputs (DataLoadPre (π.pc code 387) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 387) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 387) 14 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 388) (movR64R64Effect (π.pc code 388) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 388) (fun s => s.RIP = (π.pc code 388)) (movR64R64Effect (π.pc code 388) 7 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 389) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 390)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 389) (ForAllInputs (DataPushPre (π.pc code 389))) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 390)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 390⟩) #v[]
    (.terminate (.call ⟨.fn "strlen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 111, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 385) (testR64R64Effect (π.pc code 385) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (testR64R64Effect (π.pc code 385) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 110, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 379) (leaR64Effect (π.pc code 379) 0 (.sib 4 none 0 (.d32 0x290))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 379) (fun s => s.RIP = (π.pc code 379)) (leaR64Effect (π.pc code 379) 0 (.sib 4 none 0 (.d32 0x290))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 380) (movR32Imm32Effect (π.pc code 380) 5 6 0x200) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 380) (fun s => s.RIP = (π.pc code 380)) (movR32Imm32Effect (π.pc code 380) 5 6 0x200) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 381) (movR64M64Effect (π.pc code 381) 2 (.rip (π.rel32 code 41))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 381) (ForAllInputs (DataLoadPre (π.pc code 381) (fun s => AddrMode.addr (.rip (π.rel32 code 41)) s ((π.pc code 381) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 381) 2 (.rip (π.rel32 code 41))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 382) (movR64R64Effect (π.pc code 382) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (movR64R64Effect (π.pc code 382) 7 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 383) (ForAllInputs (DataStorePre (π.pc code 383) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 383) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 383) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 64) (.out (π.pc code 384) (callEffect (fun _ => (π.sym "fgets")) (π.pc code 385)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 384) (ForAllInputs (DataPushPre (π.pc code 384))) (callEffect (fun _ => (π.sym "fgets")) (π.pc code 385)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 385⟩) #v[]
    (.terminate (.call ⟨.fn "fgets", RegMap.args [(0, 55), (1, 1), (2, 59), (3, 3), (4, 64), (5, 5), (6, 57), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 109, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 375) (movR32Imm32Effect (π.pc code 375) 5 6 0x4130c0) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (movR32Imm32Effect (π.pc code 375) 5 6 0x4130c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 376) (movR32Imm32Effect (π.pc code 376) 5 7 0x41309d) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (movR32Imm32Effect (π.pc code 376) 5 7 0x41309d) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 377) (xorR32R32Effect (π.pc code 377) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 377) (fun s => s.RIP = (π.pc code 377)) (xorR32R32Effect (π.pc code 377) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 378) (callEffect (fun _ => (π.sym "printf")) (π.pc code 379)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 378) (ForAllInputs (DataPushPre (π.pc code 378))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 379)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 379⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 108, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 373) (xorR32R32Effect (π.pc code 373) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 373) (fun s => s.RIP = (π.pc code 373)) (xorR32R32Effect (π.pc code 373) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 371) (cmpR32R32Effect (π.pc code 371) 3 3 12) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 12] []) (.flag .SF)) #v[3, 12]
    (.letOp (n := 56) (.out (π.pc code 371) (cmpR32R32Effect (π.pc code 371) 3 3 12) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 12] []) (.flag .OF)) #v[3, 12]
    (.letOp (n := 57) (.exec (π.pc code 371) (fun s => s.RIP = (π.pc code 371)) (cmpR32R32Effect (π.pc code 371) 3 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 369) (addR64Imm8Effect (π.pc code 369) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 369) (fun s => s.RIP = (π.pc code 369)) (addR64Imm8Effect (π.pc code 369) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 84, RegMap.args [(1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 367) (xorR32R32Effect (π.pc code 367) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 367) (fun s => s.RIP = (π.pc code 367)) (xorR32R32Effect (π.pc code 367) 3 15 15) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b102 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 9, RegMap.args (entryMap (live 102)) 55⟩)

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 351) (movdqaXmmM128Effect (π.pc code 351) 8 0 (.rip (π.rel32 code 37))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 351) (ForAllInputs (DataAlignedLoadPre (π.pc code 351) (fun s => AddrMode.addr (.rip (π.rel32 code 37)) s ((π.pc code 351) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 351) 8 0 (.rip (π.rel32 code 37))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 352) (movR64M64Effect (π.pc code 352) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 352) (ForAllInputs (DataLoadPre (π.pc code 352) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 352) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 352) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 353) (leaR64Effect (π.pc code 353) 6 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (leaR64Effect (π.pc code 353) 6 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 354) (movR64R64Effect (π.pc code 354) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 354) (fun s => s.RIP = (π.pc code 354)) (movR64R64Effect (π.pc code 354) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 355) (movR64Imm64Effect (π.pc code 355) 0 0x5d54534e492f5b) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 355) (fun s => s.RIP = (π.pc code 355)) (movR64Imm64Effect (π.pc code 355) 0 0x5d54534e492f5b) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 356) (ForAllInputs (DataStorePre (π.pc code 356) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 356) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 356) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 66) (.exec (π.pc code 357) (ForAllInputs (DataAlignedStorePre (π.pc code 357) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 357) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 357) 5 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 67) (.out (π.pc code 358) (movdqaXmmM128Effect (π.pc code 358) 8 0 (.rip (π.rel32 code 38))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 358) (ForAllInputs (DataAlignedLoadPre (π.pc code 358) (fun s => AddrMode.addr (.rip (π.rel32 code 38)) s ((π.pc code 358) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 358) 8 0 (.rip (π.rel32 code 38))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 359) (ForAllInputs (DataAlignedStorePre (π.pc code 359) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 359) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 359) 5 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 70) (.exec (π.pc code 360) (ForAllInputs (DataStorePre (π.pc code 360) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x7f)) s ((π.pc code 360) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 360) 0 (.sib 4 none 0 (.d8 0x7f))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 71) (.out (π.pc code 361) (leaR64Effect (π.pc code 361) 0 (.sib 4 none 0 (.d32 0x490))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 361) (fun s => s.RIP = (π.pc code 361)) (leaR64Effect (π.pc code 361) 0 (.sib 4 none 0 (.d32 0x490))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 362) (ForAllInputs (DataStorePre (π.pc code 362) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 362) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 362) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[71, 4]
    (.letOp (n := 74) (.out (π.pc code 363) (movR64R64Effect (π.pc code 363) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 363) (fun s => s.RIP = (π.pc code 363)) (movR64R64Effect (π.pc code 363) 7 0) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 76) (.out (π.pc code 364) (xorR32R32Effect (π.pc code 364) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 77) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (xorR32R32Effect (π.pc code 364) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 78) (.out (π.pc code 365) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 366)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 79) (.exec (π.pc code 365) (ForAllInputs (DataPushPre (π.pc code 365))) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 366)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 80) (.const ⟨64, π.pc code 366⟩) #v[]
    (.terminate (.call ⟨.fn "sprintf", RegMap.args [(0, 76), (1, 57), (2, 61), (3, 3), (4, 78), (5, 5), (6, 59), (7, 74), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩ { target := .local 102, kept := #v[], arity := rfl, guard := some (Fin.last 80) })))))))))))))))))))))))))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 349) (xorR32R32Effect (π.pc code 349) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 349) (fun s => s.RIP = (π.pc code 349)) (xorR32R32Effect (π.pc code 349) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 347) (cmpR32R32Effect (π.pc code 347) 3 12 3) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 3] []) (.flag .ZF)) #v[12, 3]
    (.letOp (n := 56) (.out (π.pc code 347) (cmpR32R32Effect (π.pc code 347) 3 12 3) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 3] []) (.flag .SF)) #v[12, 3]
    (.letOp (n := 57) (.out (π.pc code 347) (cmpR32R32Effect (π.pc code 347) 3 12 3) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 3] []) (.flag .OF)) #v[12, 3]
    (.letOp (n := 58) (.exec (π.pc code 347) (fun s => s.RIP = (π.pc code 347)) (cmpR32R32Effect (π.pc code 347) 3 12 3) (Reg.operands [.gpr 12, .gpr 3] [])) #v[12, 3]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 103, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 100, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 341) (movzxR32M8Effect (π.pc code 341) 5 0 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 341) (ForAllInputs (DataLoadPre (π.pc code 341) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 341) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 341) 5 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 342) (movR64M64Effect (π.pc code 342) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 342) (ForAllInputs (DataLoadPre (π.pc code 342) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 342) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 342) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 343) (addR32R32Effect (π.pc code 343) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 343) (fun s => s.RIP = (π.pc code 343)) (addR32R32Effect (π.pc code 343) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 344) (cdqeEffect (π.pc code 344) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 344) (fun s => s.RIP = (π.pc code 344)) (cdqeEffect (π.pc code 344) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 345) (leaR64Effect (π.pc code 345) 7 (.sib 7 (some 0) 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 345) (fun s => s.RIP = (π.pc code 345)) (leaR64Effect (π.pc code 345) 7 (.sib 7 (some 0) 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 0] [])) #v[57, 61]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 337) (movR64M64Effect (π.pc code 337) 7 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 337) (ForAllInputs (DataLoadPre (π.pc code 337) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 337) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 337) 7 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 338) (movR32M32LowEffect (π.pc code 338) 1 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 338) (ForAllInputs (DataLoadPre (π.pc code 338) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 338) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 338) 1 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 339) (cmpR32Imm8Effect (π.pc code 339) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 339) (fun s => s.RIP = (π.pc code 339)) (cmpR32Imm8Effect (π.pc code 339) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 61, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 98, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 332) (movR64M64Effect (π.pc code 332) 2 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 332) (ForAllInputs (DataLoadPre (π.pc code 332) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 332) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 332) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 333) (xorR32R32Effect (π.pc code 333) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (xorR32R32Effect (π.pc code 333) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 334) (movR32Imm32Effect (π.pc code 334) 5 6 0x413077) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (movR32Imm32Effect (π.pc code 334) 5 6 0x413077) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 335) (ForAllInputs (DataStorePre (π.pc code 335) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 335) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 335) 7 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 62) (.out (π.pc code 336) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 337)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 336) (ForAllInputs (DataPushPre (π.pc code 336))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 337)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 337⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 97, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 331) (addR64Imm8Effect (π.pc code 331) 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (addR64Imm8Effect (π.pc code 331) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 96, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 328) (cmpM8Imm8Effect (π.pc code 328) 3 (.base 7 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 328) (ForAllInputs (DataLoadPre (π.pc code 328) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 328) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 328) 3 (.base 7 .none) 0x20) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 329) (ForAllInputs (DataStorePre (π.pc code 329) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 329) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 329) 1 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 58) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 58) ⟨.local 96, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 95, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 326) (ForAllInputs (DataStorePre (π.pc code 326) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 326) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 326) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 323) (leaR64Effect (π.pc code 323) 0 (.sib 3 (some 0) 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3, .gpr 0] []) (.reg (.gpr 0))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 323) (fun s => s.RIP = (π.pc code 323)) (leaR64Effect (π.pc code 323) 0 (.sib 3 (some 0) 0 (.d8 0xff))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.out (π.pc code 324) (cmpM8Imm8Effect (π.pc code 324) 3 (.base 0 .none) 0xa) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 324) (ForAllInputs (DataLoadPre (π.pc code 324) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 324) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 324) 3 (.base 0 .none) 0xa) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 93, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 321) (testR64R64Effect (π.pc code 321) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 321) (fun s => s.RIP = (π.pc code 321)) (testR64R64Effect (π.pc code 321) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 92, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 319) (movR64R64Effect (π.pc code 319) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 319) (fun s => s.RIP = (π.pc code 319)) (movR64R64Effect (π.pc code 319) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 320) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 321)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 320) (ForAllInputs (DataPushPre (π.pc code 320))) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 321)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 321⟩) #v[]
    (.terminate (.call ⟨.fn "strlen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 91, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 317) (testR64R64Effect (π.pc code 317) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 317) (fun s => s.RIP = (π.pc code 317)) (testR64R64Effect (π.pc code 317) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 312) (leaR64Effect (π.pc code 312) 3 (.sib 4 none 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (leaR64Effect (π.pc code 312) 3 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 313) (movR32Imm32Effect (π.pc code 313) 5 6 0x200) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (movR32Imm32Effect (π.pc code 313) 5 6 0x200) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 314) (movR64M64Effect (π.pc code 314) 2 (.rip (π.rel32 code 33))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 314) (ForAllInputs (DataLoadPre (π.pc code 314) (fun s => AddrMode.addr (.rip (π.rel32 code 33)) s ((π.pc code 314) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 314) 2 (.rip (π.rel32 code 33))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 315) (movR64R64Effect (π.pc code 315) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 315) (fun s => s.RIP = (π.pc code 315)) (movR64R64Effect (π.pc code 315) 7 3) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 316) (callEffect (fun _ => (π.sym "fgets")) (π.pc code 317)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 316) (ForAllInputs (DataPushPre (π.pc code 316))) (callEffect (fun _ => (π.sym "fgets")) (π.pc code 317)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 317⟩) #v[]
    (.terminate (.call ⟨.fn "fgets", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 55), (4, 63), (5, 5), (6, 57), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 89, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 308) (movR32Imm32Effect (π.pc code 308) 5 6 0x4131d8) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 308) (fun s => s.RIP = (π.pc code 308)) (movR32Imm32Effect (π.pc code 308) 5 6 0x4131d8) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 309) (movR32Imm32Effect (π.pc code 309) 5 7 0x41309d) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 309) (fun s => s.RIP = (π.pc code 309)) (movR32Imm32Effect (π.pc code 309) 5 7 0x41309d) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 310) (xorR32R32Effect (π.pc code 310) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 310) (fun s => s.RIP = (π.pc code 310)) (xorR32R32Effect (π.pc code 310) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 311) (callEffect (fun _ => (π.sym "printf")) (π.pc code 312)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 311) (ForAllInputs (DataPushPre (π.pc code 311))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 312)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 312⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 88, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 302) (movzxR32M8Effect (π.pc code 302) 5 0 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 302) (ForAllInputs (DataLoadPre (π.pc code 302) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 302) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 302) 5 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 303) (movR64M64Effect (π.pc code 303) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 303) (ForAllInputs (DataLoadPre (π.pc code 303) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 303) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 303) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 304) (addR32R32Effect (π.pc code 304) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (addR32R32Effect (π.pc code 304) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 305) (cdqeEffect (π.pc code 305) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (cdqeEffect (π.pc code 305) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 306) (leaR64Effect (π.pc code 306) 1 (.sib 1 (some 0) 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (leaR64Effect (π.pc code 306) 1 (.sib 1 (some 0) 0 (.d8 0x20))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 61]
    (.terminate (.br ⟨.local 74, RegMap.args [(0, 61), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 299) (movR64M64Effect (π.pc code 299) 1 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 299) (ForAllInputs (DataLoadPre (π.pc code 299) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 299) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 299) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 300) (cmpR32Imm8Effect (π.pc code 300) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (cmpR32Imm8Effect (π.pc code 300) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 74, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 86, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 293) (movR64M64Effect (π.pc code 293) 2 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 293) (ForAllInputs (DataLoadPre (π.pc code 293) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 293) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 293) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 294) (movR64R64Effect (π.pc code 294) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR64R64Effect (π.pc code 294) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 295) (xorR32R32Effect (π.pc code 295) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 295) (fun s => s.RIP = (π.pc code 295)) (xorR32R32Effect (π.pc code 295) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 296) (movR32Imm32Effect (π.pc code 296) 5 6 0x413077) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 296) (fun s => s.RIP = (π.pc code 296)) (movR32Imm32Effect (π.pc code 296) 5 6 0x413077) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 297) (ForAllInputs (DataStorePre (π.pc code 297) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 297) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 297) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 64) (.out (π.pc code 298) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 299)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 298) (ForAllInputs (DataPushPre (π.pc code 298))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 299)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 299⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 64), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 85, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 291) (cmpM8Imm8Effect (π.pc code 291) 3 (.base 1 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 291) (ForAllInputs (DataLoadPre (π.pc code 291) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 291) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 291) 3 (.base 1 .none) 0x20) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 104, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 84, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 289) (ForAllInputs (DataStorePre (π.pc code 289) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 289) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 289) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 286) (leaR64Effect (π.pc code 286) 0 (.sib 3 (some 0) 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3, .gpr 0] []) (.reg (.gpr 0))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (leaR64Effect (π.pc code 286) 0 (.sib 3 (some 0) 0 (.d8 0xff))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.out (π.pc code 287) (cmpM8Imm8Effect (π.pc code 287) 3 (.base 0 .none) 0xa) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 287) (ForAllInputs (DataLoadPre (π.pc code 287) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 287) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 287) 3 (.base 0 .none) 0xa) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 30, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 82, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b80 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 22, RegMap.args (entryMap (live 80)) 55⟩)

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 283) (movR64M64Effect (π.pc code 283) 7 (.rip (π.rel32 code 29))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 283) (ForAllInputs (DataLoadPre (π.pc code 283) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 283) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 283) 7 (.rip (π.rel32 code 29))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 284) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 285)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 284) (ForAllInputs (DataPushPre (π.pc code 284))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 285)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 285⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 80, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 279) (movR64R64Effect (π.pc code 279) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (movR64R64Effect (π.pc code 279) 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 280) (movR32Imm32Effect (π.pc code 280) 5 7 0x41309d) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (movR32Imm32Effect (π.pc code 280) 5 7 0x41309d) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 281) (xorR32R32Effect (π.pc code 281) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (xorR32R32Effect (π.pc code 281) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 282) (callEffect (fun _ => (π.sym "printf")) (π.pc code 283)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 282) (ForAllInputs (DataPushPre (π.pc code 282))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 283)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 283⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 79, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 276) (subR32Imm8Effect (π.pc code 276) 3 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (subR32Imm8Effect (π.pc code 276) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 277) (cmpR32Imm8Effect (π.pc code 277) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 277) (cmpR32Imm8Effect (π.pc code 277) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (cmpR32Imm8Effect (π.pc code 277) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 79, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 78, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 273) (leaR32Effect (π.pc code 273) 3 2 (.base 0 (.d8 0xe0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (leaR32Effect (π.pc code 273) 3 2 (.base 0 (.d8 0xe0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 274) (cmpR32Imm8Effect (π.pc code 274) 3 2 0x5e) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 274) (cmpR32Imm8Effect (π.pc code 274) 3 2 0x5e) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (cmpR32Imm8Effect (π.pc code 274) 3 2 0x5e) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 78, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 77, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 271) (cmpM8Imm8Effect (π.pc code 271) 4 (.base 1 (.d8 0x1)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 271) (ForAllInputs (DataLoadPre (π.pc code 271) (fun s => AddrMode.addr (.base 1 (.d8 0x1)) s ((π.pc code 271) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 271) 4 (.base 1 (.d8 0x1)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 78, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 268) (movzxR32M8Effect (π.pc code 268) 3 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 268) (ForAllInputs (DataLoadPre (π.pc code 268) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 268) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 268) 3 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 269) (testR8R8Effect (π.pc code 269) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 269) (fun s => s.RIP = (π.pc code 269)) (testR8R8Effect (π.pc code 269) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 79, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 75, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 265) (movR64M64Effect (π.pc code 265) 1 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 265) (ForAllInputs (DataLoadPre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 265) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 265) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 266) (testR64R64Effect (π.pc code 266) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (testR64R64Effect (π.pc code 266) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 79, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 74, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 263) (cmpR32Imm8Effect (π.pc code 263) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (cmpR32Imm8Effect (π.pc code 263) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 86, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 73, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 257) (movR64M64Effect (π.pc code 257) 2 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 257) (ForAllInputs (DataLoadPre (π.pc code 257) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 257) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 257) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 258) (xorR32R32Effect (π.pc code 258) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (xorR32R32Effect (π.pc code 258) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 259) (movR32Imm32Effect (π.pc code 259) 5 6 0x413077) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (movR32Imm32Effect (π.pc code 259) 5 6 0x413077) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 260) (movR64R64Effect (π.pc code 260) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (movR64R64Effect (π.pc code 260) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.exec (π.pc code 261) (ForAllInputs (DataStorePre (π.pc code 261) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 261) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 261) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 64) (.out (π.pc code 262) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 263)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 262) (ForAllInputs (DataPushPre (π.pc code 262))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 263)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 263⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 64), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 72, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 252) (movR64M64Effect (π.pc code 252) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 252) (ForAllInputs (DataLoadPre (π.pc code 252) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 252) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 252) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 253) (movR64M64Effect (π.pc code 253) 2 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 253) (ForAllInputs (DataLoadPre (π.pc code 253) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 253) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 253) 2 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 254) (movR64M64Effect (π.pc code 254) 1 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 0] []) (.reg (.gpr 1))) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 254) (ForAllInputs (DataLoadPre (π.pc code 254) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 254) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 254) 1 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.out (π.pc code 255) (cmpR32Imm8Effect (π.pc code 255) 3 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (cmpR32Imm8Effect (π.pc code 255) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 83, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 250) (movsxdR64R32Effect (π.pc code 250) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (movsxdR64R32Effect (π.pc code 250) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 251) (shlR64Effect (π.pc code 251) 4 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (shlR64Effect (π.pc code 251) 4 0 3) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 248) (movR32M32Effect (π.pc code 248) 15 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 248) (ForAllInputs (DataLoadPre (π.pc code 248) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 248) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 248) 15 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 245) (movR64M64Effect (π.pc code 245) 7 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 245) (ForAllInputs (DataLoadPre (π.pc code 245) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 245) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 245) 7 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 246) (ForAllInputs (DataStorePre (π.pc code 246) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 246) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 246) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 58) (.out (π.pc code 247) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 248)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 247) (ForAllInputs (DataPushPre (π.pc code 247))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 248)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 248⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 68, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 244) (movR32M32LowEffect (π.pc code 244) 1 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 244) (ForAllInputs (DataLoadPre (π.pc code 244) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 244) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 244) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 67, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 239) (movR64R64Effect (π.pc code 239) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR64R64Effect (π.pc code 239) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 240) (xorR32R32Effect (π.pc code 240) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (xorR32R32Effect (π.pc code 240) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 241) (movR32Imm32Effect (π.pc code 241) 5 7 0x41309d) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movR32Imm32Effect (π.pc code 241) 5 7 0x41309d) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 242) (ForAllInputs (DataStorePre (π.pc code 242) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 242) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 242) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 62) (.out (π.pc code 243) (callEffect (fun _ => (π.sym "printf")) (π.pc code 244)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 243) (ForAllInputs (DataPushPre (π.pc code 243))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 244)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 244⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 66, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 236) (subR32Imm8Effect (π.pc code 236) 3 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (subR32Imm8Effect (π.pc code 236) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 237) (cmpR32Imm8Effect (π.pc code 237) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 237) (cmpR32Imm8Effect (π.pc code 237) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (cmpR32Imm8Effect (π.pc code 237) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 67, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 65, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 233) (leaR32Effect (π.pc code 233) 3 2 (.base 0 (.d8 0xe0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (leaR32Effect (π.pc code 233) 3 2 (.base 0 (.d8 0xe0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 234) (cmpR32Imm8Effect (π.pc code 234) 3 2 0x5e) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 234) (cmpR32Imm8Effect (π.pc code 234) 3 2 0x5e) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (cmpR32Imm8Effect (π.pc code 234) 3 2 0x5e) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 231) (cmpM8Imm8Effect (π.pc code 231) 4 (.base 7 (.d8 0x1)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 231) (ForAllInputs (DataLoadPre (π.pc code 231) (fun s => AddrMode.addr (.base 7 (.d8 0x1)) s ((π.pc code 231) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 231) 4 (.base 7 (.d8 0x1)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 228) (movzxR32M8Effect (π.pc code 228) 3 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 228) (ForAllInputs (DataLoadPre (π.pc code 228) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 228) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 228) 3 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 229) (testR8R8Effect (π.pc code 229) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (testR8R8Effect (π.pc code 229) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 67, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 62, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 225) (movR64M64Effect (π.pc code 225) 7 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 225) (ForAllInputs (DataLoadPre (π.pc code 225) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 225) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 225) 7 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 226) (testR64R64Effect (π.pc code 226) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (testR64R64Effect (π.pc code 226) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 222) (movR32M32LowEffect (π.pc code 222) 1 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 222) (ForAllInputs (DataLoadPre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 222) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 222) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 223) (cmpR32Imm8Effect (π.pc code 223) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (cmpR32Imm8Effect (π.pc code 223) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 98, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 60, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 216) (movR64M64Effect (π.pc code 216) 2 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 216) (ForAllInputs (DataLoadPre (π.pc code 216) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 216) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 216) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 217) (xorR32R32Effect (π.pc code 217) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (xorR32R32Effect (π.pc code 217) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 218) (movR32Imm32Effect (π.pc code 218) 5 6 0x413077) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (movR32Imm32Effect (π.pc code 218) 5 6 0x413077) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 219) (ForAllInputs (DataStorePre (π.pc code 219) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 219) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 219) 1 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 62) (.exec (π.pc code 220) (ForAllInputs (DataStorePre (π.pc code 220) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 220) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 220) 7 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 63) (.out (π.pc code 221) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 222)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 221) (ForAllInputs (DataPushPre (π.pc code 221))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 222)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 222⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 59, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 211) (movR64M64Effect (π.pc code 211) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 211) (ForAllInputs (DataLoadPre (π.pc code 211) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 211) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 211) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 212) (movR64M64Effect (π.pc code 212) 2 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 212) (ForAllInputs (DataLoadPre (π.pc code 212) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 212) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 212) 2 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 213) (movR64M64Effect (π.pc code 213) 7 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2, .gpr 0] []) (.reg (.gpr 7))) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 213) (ForAllInputs (DataLoadPre (π.pc code 213) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 213) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 213) 7 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.out (π.pc code 214) (cmpR32Imm8Effect (π.pc code 214) 4 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (cmpR32Imm8Effect (π.pc code 214) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 209) (movsxdR64R32Effect (π.pc code 209) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (movsxdR64R32Effect (π.pc code 209) 3 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 210) (shlR64Effect (π.pc code 210) 4 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (shlR64Effect (π.pc code 210) 4 0 3) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b55 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 22, RegMap.args (entryMap (live 55)) 55⟩)

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 206) (cmpR32Imm8Effect (π.pc code 206) 4 15 0x2) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (cmpR32Imm8Effect (π.pc code 206) 4 15 0x2) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 203) (movR32R32Effect (π.pc code 203) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (movR32R32Effect (π.pc code 203) 3 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 204) (cmpR32R32Effect (π.pc code 204) 3 3 12) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 12] []) (.flag .SF)) #v[3, 12]
    (.letOp (n := 58) (.out (π.pc code 204) (cmpR32R32Effect (π.pc code 204) 3 3 12) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 12] []) (.flag .OF)) #v[3, 12]
    (.letOp (n := 59) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (cmpR32R32Effect (π.pc code 204) 3 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 60) (.pure (condOp 13)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 201) (movR64R64Effect (π.pc code 201) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (movR64R64Effect (π.pc code 201) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 202) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 203)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 202) (ForAllInputs (DataPushPre (π.pc code 202))) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 203)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 203⟩) #v[]
    (.terminate (.call ⟨.fn "sample.part.0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 53, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b51 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 45, RegMap.args (entryMap (live 51)) 55⟩)

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 197) (movR32R32Effect (π.pc code 197) 3 15 1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 1] []) (.reg (.gpr 15))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (movR32R32Effect (π.pc code 197) 3 15 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 1 0x2) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (cmpR32Imm8Effect (π.pc code 198) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 194) (movR32R32Effect (π.pc code 194) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (movR32R32Effect (π.pc code 194) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 195) (cmpR32R32Effect (π.pc code 195) 3 12 3) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 3] []) (.flag .ZF)) #v[12, 3]
    (.letOp (n := 58) (.out (π.pc code 195) (cmpR32R32Effect (π.pc code 195) 3 12 3) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 3] []) (.flag .SF)) #v[12, 3]
    (.letOp (n := 59) (.out (π.pc code 195) (cmpR32R32Effect (π.pc code 195) 3 12 3) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 3] []) (.flag .OF)) #v[12, 3]
    (.letOp (n := 60) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (cmpR32R32Effect (π.pc code 195) 3 12 3) (Reg.operands [.gpr 12, .gpr 3] [])) #v[12, 3]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 43, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 50, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 192) (movR64R64Effect (π.pc code 192) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (movR64R64Effect (π.pc code 192) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 193) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 194)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 193) (ForAllInputs (DataPushPre (π.pc code 193))) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 194)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 194⟩) #v[]
    (.terminate (.call ⟨.fn "sample.part.0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 49, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 183) (movR64M64Effect (π.pc code 183) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 183) (ForAllInputs (DataLoadPre (π.pc code 183) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 183) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 183) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 184) (addR64Imm32Effect (π.pc code 184) 4 0x918) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (addR64Imm32Effect (π.pc code 184) 4 0x918) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 185) (popR64Effect (π.pc code 185) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 185) (popR64Effect (π.pc code 185) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 185) (ForAllInputs (DataPopPre (π.pc code 185))) (popR64Effect (π.pc code 185) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 186) (popR64Effect (π.pc code 186) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 186) (popR64Effect (π.pc code 186) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 186) (ForAllInputs (DataPopPre (π.pc code 186))) (popR64Effect (π.pc code 186) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 187) (popR64Effect (π.pc code 187) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 187) (popR64Effect (π.pc code 187) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 187) (ForAllInputs (DataPopPre (π.pc code 187))) (popR64Effect (π.pc code 187) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 188) (popR64Effect (π.pc code 188) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 188) (popR64Effect (π.pc code 188) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 188) (ForAllInputs (DataPopPre (π.pc code 188))) (popR64Effect (π.pc code 188) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 189) (popR64Effect (π.pc code 189) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 189) (popR64Effect (π.pc code 189) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 189) (ForAllInputs (DataPopPre (π.pc code 189))) (popR64Effect (π.pc code 189) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 190) (popR64Effect (π.pc code 190) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 190) (popR64Effect (π.pc code 190) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 190) (ForAllInputs (DataPopPre (π.pc code 190))) (popR64Effect (π.pc code 190) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.terminate (.br ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 181) (movR32Imm32Effect (π.pc code 181) 5 7 0xa) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movR32Imm32Effect (π.pc code 181) 5 7 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 182) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 183)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 182) (ForAllInputs (DataPushPre (π.pc code 182))) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 183)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 183⟩) #v[]
    (.terminate (.call ⟨.fn "putchar", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 47, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 179) (cmpMREffect (π.pc code 179) 4 32 5 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 4] []) (.flag .ZF)) #v[5, 4]
    (.letOp (n := 56) (.exec (π.pc code 179) (ForAllInputs (DataLoadPre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 179) + BitVec.ofNat 64 4)) 4)) (cmpMREffect (π.pc code 179) 4 32 5 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 5, .gpr 4] [])) #v[5, 4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 176) (movR32Imm32Effect (π.pc code 176) 5 7 0xa) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (movR32Imm32Effect (π.pc code 176) 5 7 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 177) (movR32Imm32Effect (π.pc code 177) 6 15 0x2) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (movR32Imm32Effect (π.pc code 177) 6 15 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 178) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 179)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 178) (ForAllInputs (DataPushPre (π.pc code 178))) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 179)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 179⟩) #v[]
    (.terminate (.call ⟨.fn "putchar", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 45, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 174) (cmpR32Imm8Effect (π.pc code 174) 3 1 0x2) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (cmpR32Imm8Effect (π.pc code 174) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 172) (cmpR32R32Effect (π.pc code 172) 3 12 3) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 3] []) (.flag .ZF)) #v[12, 3]
    (.letOp (n := 56) (.out (π.pc code 172) (cmpR32R32Effect (π.pc code 172) 3 12 3) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 3] []) (.flag .SF)) #v[12, 3]
    (.letOp (n := 57) (.out (π.pc code 172) (cmpR32R32Effect (π.pc code 172) 3 12 3) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 3] []) (.flag .OF)) #v[12, 3]
    (.letOp (n := 58) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (cmpR32R32Effect (π.pc code 172) 3 12 3) (Reg.operands [.gpr 12, .gpr 3] [])) #v[12, 3]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 164) (movssXmmM32Effect (π.pc code 164) 5 1 (.sib 6 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 6, .gpr 2] []) (.reg (.xmm 1))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 164) (ForAllInputs (DataLoadPre (π.pc code 164) (fun s => AddrMode.addr (.sib 6 (some 2) 2 .none) s ((π.pc code 164) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 164) 5 1 (.sib 6 (some 2) 2 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.out (π.pc code 165) (comissXmmXmmEffect (π.pc code 165) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 165) (comissXmmXmmEffect (π.pc code 165) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[55, 23, 39]
    (.letOp (n := 59) (.out (π.pc code 165) (comissXmmXmmEffect (π.pc code 165) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 165) (FpMasked (fun s => s.RIP = (π.pc code 165))) (comissXmmXmmEffect (π.pc code 165) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 61) (.out (π.pc code 166) (maxssXmmXmmEffect (π.pc code 166) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 57]
    (.letOp (n := 62) (.out (π.pc code 166) (maxssXmmXmmEffect (π.pc code 166) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 57]
    (.letOp (n := 63) (.exec (π.pc code 166) (FpMasked (fun s => s.RIP = (π.pc code 166))) (maxssXmmXmmEffect (π.pc code 166) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 57]
    (.letOp (n := 64) (.out (π.pc code 167) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 167) 3 1 2)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 1))) #v[1, 2, 58, 59]
    (.letOp (n := 65) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 167) 3 1 2)) (Reg.operands [.gpr 1, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[1, 2, 58, 59]
    (.letOp (n := 66) (.out (π.pc code 168) (addR64Imm8Effect (π.pc code 168) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 67) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (addR64Imm8Effect (π.pc code 168) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 68) (.out (π.pc code 169) (movapsXmmXmmEffect (π.pc code 169) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[62]
    (.letOp (n := 69) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (movapsXmmXmmEffect (π.pc code 169) 3 0 1) (Reg.operands [.xmm 1] [])) #v[62]
    (.letOp (n := 70) (.out (π.pc code 170) (cmpR64R64Effect (π.pc code 170) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 66]
    (.letOp (n := 71) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (cmpR64R64Effect (π.pc code 170) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 66]
    (.letOp (n := 72) (.pure (condOp 5)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 41, RegMap.args [(0, 0), (1, 64), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 70), (22, 22), (23, 68), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 64), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 70), (22, 22), (23, 68), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (fun _ => nopEffect (π.pc code 163) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 157) (movR32M32Effect (π.pc code 157) 0 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 157) (ForAllInputs (DataLoadPre (π.pc code 157) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 157) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 157) 0 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 158) (movssXmmM32Effect (π.pc code 158) 4 0 (.base 6 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 6] []) (.reg (.xmm 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 158) (ForAllInputs (DataLoadPre (π.pc code 158) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 158) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 158) 4 0 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 159) (movR32Imm32Effect (π.pc code 159) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR32Imm32Effect (π.pc code 159) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 160) (xorR32R32Effect (π.pc code 160) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (xorR32R32Effect (π.pc code 160) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 161) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 64) (.out (π.pc code 161) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[55]
    (.letOp (n := 65) (.out (π.pc code 161) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 67) (.pure (condOp 14)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 99, RegMap.args [(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 40, RegMap.args [(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b38 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 48, RegMap.args (entryMap (live 38)) 56⟩ ⟨.local 39, RegMap.args (entryMap (live 38)) 56⟩))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 152) (pxorXmmXmmEffect (π.pc code 152) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 56) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (pxorXmmXmmEffect (π.pc code 152) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 57) (.out (π.pc code 153) (ucomissXmmM32Effect (π.pc code 153) 5 2 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 13] []) (.reg (.mxcsr))) #v[55, 39, 13]
    (.letOp (n := 58) (.out (π.pc code 153) (ucomissXmmM32Effect (π.pc code 153) 5 2 (.base 13 (.d8 0x10))) (EffectPart.reads (.flag .PF) [.xmm 2, .mxcsr, .gpr 13] []) (.flag .PF)) #v[55, 39, 13]
    (.letOp (n := 59) (.out (π.pc code 153) (ucomissXmmM32Effect (π.pc code 153) 5 2 (.base 13 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.xmm 2, .mxcsr, .gpr 13] []) (.flag .ZF)) #v[55, 39, 13]
    (.letOp (n := 60) (.exec (π.pc code 153) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 153) (fun s => AddrMode.addr (.base 13 (.d8 0x10)) s ((π.pc code 153) + BitVec.ofNat 64 5)) 4))) (ucomissXmmM32Effect (π.pc code 153) 5 2 (.base 13 (.d8 0x10))) (Reg.operands [.xmm 2, .mxcsr, .gpr 13] [])) #v[55, 39, 13]
    (.letOp (n := 61) (.out (π.pc code 154) (movR64R64Effect (π.pc code 154) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (movR64R64Effect (π.pc code 154) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.pure (condOp 10)) #v[58]
    (.terminate (.condBr (Fin.last 63) ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (movR64M64Effect (π.pc code 145) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 145) (ForAllInputs (DataLoadPre (π.pc code 145) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 145) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 145) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 146) (cmpR32Imm8Effect (π.pc code 146) 4 15 0x2) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (cmpR32Imm8Effect (π.pc code 146) 4 15 0x2) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 147) (movR32R32Effect (π.pc code 147) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (movR32R32Effect (π.pc code 147) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 148) (movR32R32Effect (π.pc code 148) 3 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (movR32R32Effect (π.pc code 148) 3 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 149) (atFlags (condHolds 4) (setccR8Effect (π.pc code 149) 4 14)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 14))) #v[14, 57]
    (.letOp (n := 64) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 149) 4 14)) (Reg.operands [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[14, 57]
    (.letOp (n := 65) (.out (π.pc code 150) (addR32Imm8Effect (π.pc code 150) 3 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (addR32Imm8Effect (π.pc code 150) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 67) (.out (π.pc code 151) (callEffect (fun _ => (π.sym "forward")) (π.pc code 152)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 151) (ForAllInputs (DataPushPre (π.pc code 151))) (callEffect (fun _ => (π.sym "forward")) (π.pc code 152)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 152⟩) #v[]
    (.terminate (.call ⟨.fn "forward", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 67), (5, 65), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 63), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (movR64M64Effect (π.pc code 141) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 141) (ForAllInputs (DataLoadPre (π.pc code 141) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 141) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 141) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 142) (movsxdR64R32Effect (π.pc code 142) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (movsxdR64R32Effect (π.pc code 142) 3 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 143) (addR32Imm8Effect (π.pc code 143) 3 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (addR32Imm8Effect (π.pc code 143) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 144) (movR32M32Effect (π.pc code 144) 15 (.sib 1 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 1, .gpr 0] []) (.reg (.gpr 15))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 144) (ForAllInputs (DataLoadPre (π.pc code 144) (fun s => AddrMode.addr (.sib 1 (some 0) 2 .none) s ((π.pc code 144) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 144) 15 (.sib 1 (some 0) 2 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 57]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 57), (1, 55), (3, 59), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (cmpR32R32Effect (π.pc code 139) 3 3 12) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 12] []) (.flag .SF)) #v[3, 12]
    (.letOp (n := 56) (.out (π.pc code 139) (cmpR32R32Effect (π.pc code 139) 3 3 12) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 12] []) (.flag .OF)) #v[3, 12]
    (.letOp (n := 57) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (cmpR32R32Effect (π.pc code 139) 3 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 36, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (movR32M32Effect (π.pc code 138) 12 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 138) (ForAllInputs (DataLoadPre (π.pc code 138) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 138) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 138) 12 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 34, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 135) (movR32Imm32Effect (π.pc code 135) 5 7 0x4130b4) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (movR32Imm32Effect (π.pc code 135) 5 7 0x4130b4) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 136) (xorR32R32Effect (π.pc code 136) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (xorR32R32Effect (π.pc code 136) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 137) (callEffect (fun _ => (π.sym "printf")) (π.pc code 138)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 137) (ForAllInputs (DataPushPre (π.pc code 137))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 138)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 138⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 127) (movR64M64Effect (π.pc code 127) 8 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 127) (ForAllInputs (DataLoadPre (π.pc code 127) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 127) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 127) 8 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 128) (movR64R64Effect (π.pc code 128) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (movR64R64Effect (π.pc code 128) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 129) (xorR32R32Effect (π.pc code 129) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (xorR32R32Effect (π.pc code 129) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 130) (movR64M64Effect (π.pc code 130) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 130) (ForAllInputs (DataLoadPre (π.pc code 130) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 130) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 130) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 131) (leaR64Effect (π.pc code 131) 9 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (leaR64Effect (π.pc code 131) 9 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 132) (movR32Imm32Effect (π.pc code 132) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (movR32Imm32Effect (π.pc code 132) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 133) (xorR32R32Effect (π.pc code 133) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (xorR32R32Effect (π.pc code 133) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 134) (callEffect (fun _ => (π.sym "encode")) (π.pc code 135)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 134) (ForAllInputs (DataPushPre (π.pc code 134))) (callEffect (fun _ => (π.sym "encode")) (π.pc code 135)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 135⟩) #v[]
    (.terminate (.call ⟨.fn "encode", RegMap.args [(0, 0), (1, 59), (2, 65), (3, 67), (4, 69), (5, 5), (6, 57), (7, 61), (8, 55), (9, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 32, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (movR64M64Effect (π.pc code 117) 3 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 117) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 117) 3 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 118) (movR64M64Effect (π.pc code 118) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 118) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 118) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 119) (movR32Imm32Effect (π.pc code 119) 5 0 0x5d) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (movR32Imm32Effect (π.pc code 119) 5 0 0x5d) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 120) (movdqaXmmM128Effect (π.pc code 120) 8 0 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 120) (ForAllInputs (DataAlignedLoadPre (π.pc code 120) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 120) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 120) 8 0 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 121) (movR64M64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 121) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 122) (ForAllInputs (DataStorePre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 122) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 122) 5 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 66) (.out (π.pc code 123) (xorR32R32Effect (π.pc code 123) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (xorR32R32Effect (π.pc code 123) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.out (π.pc code 124) (movR64R64Effect (π.pc code 124) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 69) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movR64R64Effect (π.pc code 124) 7 3) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 125) (ForAllInputs (DataAlignedStorePre (π.pc code 125) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 125) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 125) 5 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 71) (.out (π.pc code 126) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 127)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 126) (ForAllInputs (DataPushPre (π.pc code 126))) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 127)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 127⟩) #v[]
    (.terminate (.call ⟨.fn "sprintf", RegMap.args [(0, 66), (1, 1), (2, 57), (3, 55), (4, 71), (5, 5), (6, 63), (7, 68), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (testR64R64Effect (π.pc code 115) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (testR64R64Effect (π.pc code 115) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 81, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (movR64M64Effect (π.pc code 112) 3 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 112) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 112) 3 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 113) (movR64R64Effect (π.pc code 113) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (movR64R64Effect (π.pc code 113) 7 3) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 114) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 115)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 114) (ForAllInputs (DataPushPre (π.pc code 114))) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 115)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 115⟩) #v[]
    (.terminate (.call ⟨.fn "strlen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (testR64R64Effect (π.pc code 110) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (testR64R64Effect (π.pc code 110) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movR64M64Effect (π.pc code 106) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 106) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 106) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 107) (movR32Imm32Effect (π.pc code 107) 5 6 0x200) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (movR32Imm32Effect (π.pc code 107) 5 6 0x200) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 108) (movR64M64Effect (π.pc code 108) 2 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 108) 2 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 109) (callEffect (fun _ => (π.sym "fgets")) (π.pc code 110)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 109) (ForAllInputs (DataPushPre (π.pc code 109))) (callEffect (fun _ => (π.sym "fgets")) (π.pc code 110)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 110⟩) #v[]
    (.terminate (.call ⟨.fn "fgets", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 27, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR32Imm32Effect (π.pc code 102) 5 6 0x4130c0) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR32Imm32Effect (π.pc code 102) 5 6 0x4130c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 103) (movR32Imm32Effect (π.pc code 103) 5 7 0x41309d) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32Imm32Effect (π.pc code 103) 5 7 0x41309d) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 104) (xorR32R32Effect (π.pc code 104) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (xorR32R32Effect (π.pc code 104) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 105) (callEffect (fun _ => (π.sym "printf")) (π.pc code 106)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 105) (ForAllInputs (DataPushPre (π.pc code 105))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 106)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 106⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 26, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (testR8R8Effect (π.pc code 100) 3 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (testR8R8Effect (π.pc code 100) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (movR32Imm32Effect (π.pc code 99) 5 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR32Imm32Effect (π.pc code 99) 5 5 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (cmpMImm8Effect (π.pc code 97) 5 32 (.sib 4 none 0 (.d8 0x2c)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 97) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 97) 5 32 (.sib 4 none 0 (.d8 0x2c)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (movR32Imm32Effect (π.pc code 94) 5 7 0xa) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movR32Imm32Effect (π.pc code 94) 5 7 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 95) (movR32Imm32Effect (π.pc code 95) 6 15 0x2) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (movR32Imm32Effect (π.pc code 95) 6 15 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 96) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 97)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 96) (ForAllInputs (DataPushPre (π.pc code 96))) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 97)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 97⟩) #v[]
    (.terminate (.call ⟨.fn "putchar", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (cmpR32Imm8Effect (π.pc code 92) 4 15 0x2) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (cmpR32Imm8Effect (π.pc code 92) 4 15 0x2) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 69, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (cmpR32R32Effect (π.pc code 90) 3 3 12) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 12] []) (.flag .SF)) #v[3, 12]
    (.letOp (n := 56) (.out (π.pc code 90) (cmpR32R32Effect (π.pc code 90) 3 3 12) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 12] []) (.flag .OF)) #v[3, 12]
    (.letOp (n := 57) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (cmpR32R32Effect (π.pc code 90) 3 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 54, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (movssXmmM32Effect (π.pc code 82) 5 1 (.sib 6 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 6, .gpr 2] []) (.reg (.xmm 1))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 82) (ForAllInputs (DataLoadPre (π.pc code 82) (fun s => AddrMode.addr (.sib 6 (some 2) 2 .none) s ((π.pc code 82) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 82) 5 1 (.sib 6 (some 2) 2 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.out (π.pc code 83) (comissXmmXmmEffect (π.pc code 83) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 83) (comissXmmXmmEffect (π.pc code 83) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[55, 23, 39]
    (.letOp (n := 59) (.out (π.pc code 83) (comissXmmXmmEffect (π.pc code 83) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 83) (FpMasked (fun s => s.RIP = (π.pc code 83))) (comissXmmXmmEffect (π.pc code 83) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 61) (.out (π.pc code 84) (maxssXmmXmmEffect (π.pc code 84) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 57]
    (.letOp (n := 62) (.out (π.pc code 84) (maxssXmmXmmEffect (π.pc code 84) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 57]
    (.letOp (n := 63) (.exec (π.pc code 84) (FpMasked (fun s => s.RIP = (π.pc code 84))) (maxssXmmXmmEffect (π.pc code 84) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 57]
    (.letOp (n := 64) (.out (π.pc code 85) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 85) 4 15 2)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 15))) #v[15, 2, 58, 59]
    (.letOp (n := 65) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 85) 4 15 2)) (Reg.operands [.gpr 15, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[15, 2, 58, 59]
    (.letOp (n := 66) (.out (π.pc code 86) (addR64Imm8Effect (π.pc code 86) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 67) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (addR64Imm8Effect (π.pc code 86) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 68) (.out (π.pc code 87) (movapsXmmXmmEffect (π.pc code 87) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[62]
    (.letOp (n := 69) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (movapsXmmXmmEffect (π.pc code 87) 3 0 1) (Reg.operands [.xmm 1] [])) #v[62]
    (.letOp (n := 70) (.out (π.pc code 88) (cmpR64R64Effect (π.pc code 88) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 66]
    (.letOp (n := 71) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (cmpR64R64Effect (π.pc code 88) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 66]
    (.letOp (n := 72) (.pure (condOp 5)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 64), (19, 70), (22, 22), (23, 68), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 64), (19, 70), (22, 22), (23, 68), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (fun _ => nopEffect (π.pc code 81) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR32M32Effect (π.pc code 75) 0 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 75) 0 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 76) (movssXmmM32Effect (π.pc code 76) 4 0 (.base 6 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 6] []) (.reg (.xmm 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 76) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 76) 4 0 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 77) (movR32Imm32Effect (π.pc code 77) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR32Imm32Effect (π.pc code 77) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 78) (xorR32R32Effect (π.pc code 78) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (xorR32R32Effect (π.pc code 78) 3 15 15) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 64) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 0 0x1) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[55]
    (.letOp (n := 65) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 0 0x1) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR32Imm8Effect (π.pc code 79) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 67) (.pure (condOp 14)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 105, RegMap.args [(0, 55), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (19, 63), (20, 64), (21, 65), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (19, 63), (20, 64), (21, 65), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b15 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 52, RegMap.args (entryMap (live 15)) 56⟩ ⟨.local 16, RegMap.args (entryMap (live 15)) 56⟩))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (pxorXmmXmmEffect (π.pc code 70) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (pxorXmmXmmEffect (π.pc code 70) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 71) (ucomissXmmM32Effect (π.pc code 71) 5 0 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 13] []) (.reg (.mxcsr))) #v[55, 39, 13]
    (.letOp (n := 58) (.out (π.pc code 71) (ucomissXmmM32Effect (π.pc code 71) 5 0 (.base 13 (.d8 0x10))) (EffectPart.reads (.flag .PF) [.xmm 0, .mxcsr, .gpr 13] []) (.flag .PF)) #v[55, 39, 13]
    (.letOp (n := 59) (.out (π.pc code 71) (ucomissXmmM32Effect (π.pc code 71) 5 0 (.base 13 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.xmm 0, .mxcsr, .gpr 13] []) (.flag .ZF)) #v[55, 39, 13]
    (.letOp (n := 60) (.exec (π.pc code 71) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.base 13 (.d8 0x10)) s ((π.pc code 71) + BitVec.ofNat 64 5)) 4))) (ucomissXmmM32Effect (π.pc code 71) 5 0 (.base 13 (.d8 0x10))) (Reg.operands [.xmm 0, .mxcsr, .gpr 13] [])) #v[55, 39, 13]
    (.letOp (n := 61) (.out (π.pc code 72) (movR64R64Effect (π.pc code 72) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR64R64Effect (π.pc code 72) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.pure (condOp 10)) #v[58]
    (.terminate (.condBr (Fin.last 63) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpR32Imm8Effect (π.pc code 64) 3 5 0x2) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR32Imm8Effect (π.pc code 64) 3 5 0x2) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 65) (movR64M64Effect (π.pc code 65) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 65) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 65) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 66) (movR32R32Effect (π.pc code 66) 2 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movR32R32Effect (π.pc code 66) 2 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 67) (atFlags (condHolds 4) (setccR8Effect (π.pc code 67) 4 14)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 14))) #v[14, 55]
    (.letOp (n := 62) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 67) 4 14)) (Reg.operands [.gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[14, 55]
    (.letOp (n := 63) (.out (π.pc code 68) (xorR32R32Effect (π.pc code 68) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (xorR32R32Effect (π.pc code 68) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 69) (callEffect (fun _ => (π.sym "forward")) (π.pc code 70)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 69) (ForAllInputs (DataPushPre (π.pc code 69))) (callEffect (fun _ => (π.sym "forward")) (π.pc code 70)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 70⟩) #v[]
    (.terminate (.call ⟨.fn "forward", RegMap.args [(0, 0), (1, 1), (2, 63), (3, 3), (4, 65), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (movR32M32Effect (π.pc code 62) 5 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 14] []) (.reg (.gpr 5))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 62) (ForAllInputs (DataLoadPre (π.pc code 62) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 62) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 62) 5 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 63) (movR32Imm32Effect (π.pc code 63) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR32Imm32Effect (π.pc code 63) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 57), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR32M32Effect (π.pc code 59) 12 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 59) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 59) 12 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 60) (testR32R32Effect (π.pc code 60) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.out (π.pc code 60) (testR32R32Effect (π.pc code 60) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 59) (.out (π.pc code 60) (testR32R32Effect (π.pc code 60) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (testR32R32Effect (π.pc code 60) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (movR32Imm32Effect (π.pc code 56) 5 7 0x4130b4) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR32Imm32Effect (π.pc code 56) 5 7 0x4130b4) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 57) (xorR32R32Effect (π.pc code 57) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (xorR32R32Effect (π.pc code 57) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "printf")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 14 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 47) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 47) 14 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 6 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 48) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 48) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 49) (xorR32R32Effect (π.pc code 49) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (xorR32R32Effect (π.pc code 49) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 50) (xorR32R32Effect (π.pc code 50) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (xorR32R32Effect (π.pc code 50) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 51) (movR64M64Effect (π.pc code 51) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 51) (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 51) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 51) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 52) (leaR64Effect (π.pc code 52) 9 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (leaR64Effect (π.pc code 52) 9 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 53) (movR32Imm32Effect (π.pc code 53) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32Imm32Effect (π.pc code 53) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 8 14) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 8 14) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 71) (.out (π.pc code 55) (callEffect (fun _ => (π.sym "encode")) (π.pc code 56)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 55) (ForAllInputs (DataPushPre (π.pc code 55))) (callEffect (fun _ => (π.sym "encode")) (π.pc code 56)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 56⟩) #v[]
    (.terminate (.call ⟨.fn "encode", RegMap.args [(0, 0), (1, 59), (2, 67), (3, 61), (4, 71), (5, 5), (6, 57), (7, 63), (8, 69), (9, 65), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 5 2 0x5d) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 5 2 0x5d) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 36) (leaR64Effect (π.pc code 36) 0 (.sib 4 none 0 (.d32 0x490))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (leaR64Effect (π.pc code 36) 0 (.sib 4 none 0 (.d32 0x490))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 37) (leaR64Effect (π.pc code 37) 6 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (leaR64Effect (π.pc code 37) 6 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 38) (movdqaXmmM128Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 38) (ForAllInputs (DataAlignedLoadPre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 16 16)) (movdqaXmmM128Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x70)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 39) 5 2 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 64) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 40) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 40) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 67) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 7 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 68) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 42) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 42) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 69) (.out (π.pc code 43) (xorR32R32Effect (π.pc code 43) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (xorR32R32Effect (π.pc code 43) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 44) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 44) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 72) (.exec (π.pc code 45) (ForAllInputs (DataAlignedStorePre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 45) 5 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 73) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 74) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 75) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "sprintf", RegMap.args [(0, 69), (1, 1), (2, 64), (3, 3), (4, 73), (5, 5), (6, 59), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (cmpM8Imm8Effect (π.pc code 33) 8 (.sib 4 none 0 (.d32 0x90)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 33) (ForAllInputs (DataLoadPre (π.pc code 33) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x90)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 1)) (cmpM8Imm8Effect (π.pc code 33) 8 (.sib 4 none 0 (.d32 0x90)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 101, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (leaR64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d32 0x290))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (leaR64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d32 0x290))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 29) (movR64R64Effect (π.pc code 29) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64R64Effect (π.pc code 29) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 7 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 31) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 31) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 62) (.out (π.pc code 32) (callEffect (fun _ => (π.sym "strcpy")) (π.pc code 33)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 32) (ForAllInputs (DataPushPre (π.pc code 32))) (callEffect (fun _ => (π.sym "strcpy")) (π.pc code 33)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 33⟩) #v[]
    (.terminate (.call ⟨.fn "strcpy", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (testR64R64Effect (π.pc code 26) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (testR64R64Effect (π.pc code 26) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 107, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (leaR64Effect (π.pc code 22) 3 (.sib 4 none 0 (.d32 0x90))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR64Effect (π.pc code 22) 3 (.sib 4 none 0 (.d32 0x90))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 24) (movR64R64Effect (π.pc code 24) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64R64Effect (π.pc code 24) 7 3) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "strcpy")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "strcpy")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "strcpy", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 61), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (testR64R64Effect (π.pc code 20) 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (testR64R64Effect (π.pc code 20) 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 87, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 17) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 18) (testR32R32Effect (π.pc code 18) 2 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 57) (.out (π.pc code 18) (testR32R32Effect (π.pc code 18) 2 3 3) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 3] []) (.flag .SF)) #v[3, 3]
    (.letOp (n := 58) (.out (π.pc code 18) (testR32R32Effect (π.pc code 18) 2 3 3) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 3] []) (.flag .OF)) #v[3, 3]
    (.letOp (n := 59) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (testR32R32Effect (π.pc code 18) 2 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 60) (.pure (condOp 14)) #v[56, 57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR32R32Effect (π.pc code 9) 3 3 9) (EffectPart.reads (.reg (.gpr 3)) [.gpr 9] []) (.reg (.gpr 3))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32R32Effect (π.pc code 9) 3 3 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 10) (subR64Imm32Effect (π.pc code 10) 4 0x918) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm32Effect (π.pc code 10) 4 0x918) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 11) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 11) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 57]
    (.letOp (n := 60) (.out (π.pc code 12) (movR32Imm32Effect (π.pc code 12) 5 7 0x1200) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32Imm32Effect (π.pc code 12) 5 7 0x1200) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 13) 6 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 57]
    (.letOp (n := 63) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 14) 9 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 57]
    (.letOp (n := 64) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 15) 8 (.sib 4 none 0 (.d8 0x5c)) 0x0) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 16) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 17)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 16) (ForAllInputs (DataPushPre (π.pc code 16))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 17)) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 67) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 65), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 8] []) (.reg (.gpr 14))) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 14 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 12 1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 1] []) (.reg (.gpr 12))) #v[1]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 12 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[69, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[69, 3]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 63), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) .nil .nil) (.node (b95 π) .nil .nil)) (.node (b47 π) (.node (b79 π) .nil .nil) (.node
    (b111 π) .nil .nil))) (.node (b23 π) (.node (b39 π) (.node (b71 π) .nil .nil) (.node
    (b103 π) .nil .nil)) (.node (b55 π) (.node (b87 π) .nil .nil) .nil))) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) (.node (b67 π) .nil .nil) (.node (b99 π) .nil .nil)) (.node (b51 π)
    (.node (b83 π) .nil .nil) .nil)) (.node (b27 π) (.node (b43 π) (.node (b75 π) .nil .nil)
    (.node (b107 π) .nil .nil)) (.node (b59 π) (.node (b91 π) .nil .nil) .nil)))) (.node (b5 π)
    (.node (b9 π) (.node (b17 π) (.node (b33 π) (.node (b65 π) .nil .nil) (.node
    (b97 π) .nil .nil)) (.node (b49 π) (.node (b81 π) .nil .nil) (.node (b113 π) .nil .nil)))
    (.node (b25 π) (.node (b41 π) (.node (b73 π) .nil .nil) (.node (b105 π) .nil .nil)) (.node
    (b57 π) (.node (b89 π) .nil .nil) .nil))) (.node (b13 π) (.node (b21 π) (.node (b37 π) (.node
    (b69 π) .nil .nil) (.node (b101 π) .nil .nil)) (.node (b53 π) (.node (b85 π) .nil .nil) .nil))
    (.node (b29 π) (.node (b45 π) (.node (b77 π) .nil .nil) (.node (b109 π) .nil .nil)) (.node
    (b61 π) (.node (b93 π) .nil .nil) .nil))))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node
    (b16 π) (.node (b32 π) (.node (b64 π) .nil .nil) (.node (b96 π) .nil .nil)) (.node (b48 π)
    (.node (b80 π) .nil .nil) (.node (b112 π) .nil .nil))) (.node (b24 π) (.node (b40 π) (.node
    (b72 π) .nil .nil) (.node (b104 π) .nil .nil)) (.node (b56 π) (.node
    (b88 π) .nil .nil) .nil))) (.node (b12 π) (.node (b20 π) (.node (b36 π) (.node
    (b68 π) .nil .nil) (.node (b100 π) .nil .nil)) (.node (b52 π) (.node (b84 π) .nil .nil) .nil))
    (.node (b28 π) (.node (b44 π) (.node (b76 π) .nil .nil) (.node (b108 π) .nil .nil)) (.node
    (b60 π) (.node (b92 π) .nil .nil) .nil)))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node
    (b34 π) (.node (b66 π) .nil .nil) (.node (b98 π) .nil .nil)) (.node (b50 π) (.node
    (b82 π) .nil .nil) .nil)) (.node (b26 π) (.node (b42 π) (.node (b74 π) .nil .nil) (.node
    (b106 π) .nil .nil)) (.node (b58 π) (.node (b90 π) .nil .nil) .nil))) (.node (b14 π) (.node
    (b22 π) (.node (b38 π) (.node (b70 π) .nil .nil) (.node (b102 π) .nil .nil)) (.node (b54 π)
    (.node (b86 π) .nil .nil) .nil)) (.node (b30 π) (.node (b46 π) (.node (b78 π) .nil .nil)
    (.node (b110 π) .nil .nil)) (.node (b62 π) (.node (b94 π) .nil .nil) .nil))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"chat", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x405500 : Nat := 0
noncomputable abbrev block_0x405513 : Nat := 1
noncomputable abbrev block_0x40553e : Nat := 2
noncomputable abbrev block_0x40554b : Nat := 3
noncomputable abbrev block_0x405554 : Nat := 4
noncomputable abbrev block_0x405567 : Nat := 5
noncomputable abbrev block_0x405570 : Nat := 6
noncomputable abbrev block_0x405588 : Nat := 7
noncomputable abbrev block_0x405596 : Nat := 8
noncomputable abbrev block_0x4055d3 : Nat := 9
noncomputable abbrev block_0x4055f8 : Nat := 10
noncomputable abbrev block_0x405604 : Nat := 11
noncomputable abbrev block_0x40560e : Nat := 12
noncomputable abbrev block_0x405616 : Nat := 13
noncomputable abbrev block_0x40562b : Nat := 14
noncomputable abbrev block_0x40563d : Nat := 15
noncomputable abbrev block_0x405643 : Nat := 16
noncomputable abbrev block_0x40565c : Nat := 17
noncomputable abbrev block_0x405660 : Nat := 18
noncomputable abbrev block_0x40567c : Nat := 19
noncomputable abbrev block_0x405685 : Nat := 20
noncomputable abbrev block_0x40568f : Nat := 21
noncomputable abbrev block_0x40569f : Nat := 22
noncomputable abbrev block_0x4056aa : Nat := 23
noncomputable abbrev block_0x4056af : Nat := 24
noncomputable abbrev block_0x4056b8 : Nat := 25
noncomputable abbrev block_0x4056c9 : Nat := 26
noncomputable abbrev block_0x4056df : Nat := 27
noncomputable abbrev block_0x4056e4 : Nat := 28
noncomputable abbrev block_0x4056f1 : Nat := 29
noncomputable abbrev block_0x4056fa : Nat := 30
noncomputable abbrev block_0x40572a : Nat := 31
noncomputable abbrev block_0x40574a : Nat := 32
noncomputable abbrev block_0x405756 : Nat := 33
noncomputable abbrev block_0x40575b : Nat := 34
noncomputable abbrev block_0x405760 : Nat := 35
noncomputable abbrev block_0x40576f : Nat := 36
noncomputable abbrev block_0x405789 : Nat := 37
noncomputable abbrev block_0x40579b : Nat := 38
noncomputable abbrev block_0x4057a1 : Nat := 39
noncomputable abbrev block_0x4057b9 : Nat := 40
noncomputable abbrev block_0x4057c0 : Nat := 41
noncomputable abbrev block_0x4057db : Nat := 42
noncomputable abbrev block_0x4057e0 : Nat := 43
noncomputable abbrev block_0x4057e9 : Nat := 44
noncomputable abbrev block_0x4057f9 : Nat := 45
noncomputable abbrev block_0x405803 : Nat := 46
noncomputable abbrev block_0x40580d : Nat := 47
noncomputable abbrev block_0x405830 : Nat := 48
noncomputable abbrev block_0x405838 : Nat := 49
noncomputable abbrev block_0x40583f : Nat := 50
noncomputable abbrev block_0x405847 : Nat := 51
noncomputable abbrev block_0x405850 : Nat := 52
noncomputable abbrev block_0x405858 : Nat := 53
noncomputable abbrev block_0x405864 : Nat := 54
noncomputable abbrev block_0x40586e : Nat := 55
noncomputable abbrev block_0x405878 : Nat := 56
noncomputable abbrev block_0x40587f : Nat := 57
noncomputable abbrev block_0x405895 : Nat := 58
noncomputable abbrev block_0x4058af : Nat := 59
noncomputable abbrev block_0x4058bc : Nat := 60
noncomputable abbrev block_0x4058c6 : Nat := 61
noncomputable abbrev block_0x4058cd : Nat := 62
noncomputable abbrev block_0x4058d3 : Nat := 63
noncomputable abbrev block_0x4058db : Nat := 64
noncomputable abbrev block_0x4058e3 : Nat := 65
noncomputable abbrev block_0x4058f6 : Nat := 66
noncomputable abbrev block_0x4058fa : Nat := 67
noncomputable abbrev block_0x40590a : Nat := 68
noncomputable abbrev block_0x405918 : Nat := 69
noncomputable abbrev block_0x40591f : Nat := 70
noncomputable abbrev block_0x405934 : Nat := 71
noncomputable abbrev block_0x40594d : Nat := 72
noncomputable abbrev block_0x405956 : Nat := 73
noncomputable abbrev block_0x405960 : Nat := 74
noncomputable abbrev block_0x405967 : Nat := 75
noncomputable abbrev block_0x40596d : Nat := 76
noncomputable abbrev block_0x405975 : Nat := 77
noncomputable abbrev block_0x40597d : Nat := 78
noncomputable abbrev block_0x40598c : Nat := 79
noncomputable abbrev block_0x405998 : Nat := 80
noncomputable abbrev block_0x4059a0 : Nat := 81
noncomputable abbrev block_0x4059ae : Nat := 82
noncomputable abbrev block_0x4059b6 : Nat := 83
noncomputable abbrev block_0x4059bf : Nat := 84
noncomputable abbrev block_0x4059d8 : Nat := 85
noncomputable abbrev block_0x4059e6 : Nat := 86
noncomputable abbrev block_0x4059fe : Nat := 87
noncomputable abbrev block_0x405a0f : Nat := 88
noncomputable abbrev block_0x405a2b : Nat := 89
noncomputable abbrev block_0x405a34 : Nat := 90
noncomputable abbrev block_0x405a3c : Nat := 91
noncomputable abbrev block_0x405a45 : Nat := 92
noncomputable abbrev block_0x405a53 : Nat := 93
noncomputable abbrev block_0x405a60 : Nat := 94
noncomputable abbrev block_0x405a69 : Nat := 95
noncomputable abbrev block_0x405a6d : Nat := 96
noncomputable abbrev block_0x405a83 : Nat := 97
noncomputable abbrev block_0x405a95 : Nat := 98
noncomputable abbrev block_0x405aad : Nat := 99
noncomputable abbrev block_0x405ab2 : Nat := 100
noncomputable abbrev block_0x405ab9 : Nat := 101
noncomputable abbrev block_0x405b0b : Nat := 102
noncomputable abbrev block_0x405b10 : Nat := 103
noncomputable abbrev block_0x405b18 : Nat := 104
noncomputable abbrev block_0x405b21 : Nat := 105
noncomputable abbrev block_0x405b2a : Nat := 106
noncomputable abbrev block_0x405b31 : Nat := 107
noncomputable abbrev block_0x405b42 : Nat := 108
noncomputable abbrev block_0x405b63 : Nat := 109
noncomputable abbrev block_0x405b6c : Nat := 110
noncomputable abbrev block_0x405b79 : Nat := 111
noncomputable abbrev block_0x405b82 : Nat := 112
noncomputable abbrev block_0x405b90 : Nat := 113

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 114 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 114 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.chat
