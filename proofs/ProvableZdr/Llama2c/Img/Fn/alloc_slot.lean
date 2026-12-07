/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Adc
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.alloc_slot

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x4C, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x41, 0x56, 0x4C, 0x63, 0xF7, 0x48, 0x89,
    0xF7, 0x41, 0x55, 0x49, 0x8D, 0x4E, 0x0A, 0x41, 0x54, 0x4D, 0x89, 0xF4, 0x55, 0x53, 0x48, 0x83,
    0xEC, 0x28, 0x49, 0x8B, 0x14, 0xCF, 0x48, 0x85, 0xD2, 0x0F, 0x84, 0xA2, 0x08, 0x00, 0x00, 0x8B,
    0x42, 0x18, 0x85, 0xC0, 0x0F, 0x85, 0xDE, 0x01, 0x00, 0x00, 0x8B, 0x42, 0x1C, 0x48, 0x8B, 0x72,
    0x08, 0x85, 0xC0, 0x0F, 0x84, 0xD4, 0x00, 0x00, 0x00, 0x49, 0x89, 0x34, 0xCF, 0x0F, 0xB6, 0x4E,
    0x20, 0xB8, 0x02, 0x00, 0x00, 0x00, 0x8B, 0x56, 0x1C, 0xD3, 0xE0, 0x83, 0xE8, 0x01, 0x39, 0xC2,
    0x0F, 0x84, 0xFD, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x46, 0x10, 0xB8, 0x02, 0x00, 0x00, 0x00, 0x41,
    0x0F, 0xB6, 0x48, 0x08, 0xD3, 0xE0, 0x41, 0x89, 0xC9, 0x83, 0xE8, 0x01, 0x41, 0x83, 0xE1, 0x1F,
    0x85, 0xD0, 0x75, 0x15, 0x4C, 0x8B, 0x56, 0x08, 0x4C, 0x39, 0xD6, 0x0F, 0x84, 0xEC, 0x00, 0x00,
    0x00, 0x4F, 0x89, 0x54, 0xF7, 0x50, 0x4C, 0x89, 0xD6, 0x8B, 0x46, 0x18, 0x85, 0xC0, 0x74, 0x01,
    0xF4, 0x48, 0x8B, 0x46, 0x10, 0x41, 0xB8, 0x02, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x4E, 0x1C, 0x0F,
    0xB6, 0x48, 0x08, 0x41, 0xD3, 0xE0, 0x45, 0x8D, 0x50, 0xFF, 0x41, 0xF7, 0xD8, 0x8B, 0x56, 0x1C,
    0x89, 0xD1, 0x89, 0xD0, 0x44, 0x21, 0xC1, 0xF0, 0x41, 0x0F, 0xB1, 0x09, 0x39, 0xC2, 0x75, 0xED,
    0x44, 0x89, 0xD0, 0x21, 0xD0, 0x89, 0x46, 0x18, 0x0F, 0x85, 0x20, 0x01, 0x00, 0x00, 0xF4, 0x0F,
    0xB7, 0x56, 0x20, 0x66, 0xC1, 0xEA, 0x06, 0x83, 0xE2, 0x3F, 0x8D, 0x4A, 0xF9, 0x83, 0xF9, 0x1F,
    0x0F, 0x87, 0xD4, 0x07, 0x00, 0x00, 0x83, 0xEA, 0x07, 0x48, 0x63, 0xD2, 0x41, 0x0F, 0xB6, 0x8C,
    0x17, 0x70, 0x03, 0x00, 0x00, 0x84, 0xC9, 0x0F, 0x84, 0x08, 0x01, 0x00, 0x00, 0x83, 0xE9, 0x01,
    0x41, 0x88, 0x8C, 0x17, 0x70, 0x03, 0x00, 0x00, 0xE9, 0xF8, 0x00, 0x00, 0x00, 0x48, 0x39, 0xF2,
    0x74, 0x37, 0x48, 0x8B, 0x02, 0x48, 0x89, 0x70, 0x08, 0x48, 0x8B, 0x02, 0x48, 0x89, 0x06, 0x49,
    0x3B, 0x14, 0xCF, 0x74, 0x1A, 0x66, 0x0F, 0xEF, 0xC0, 0x0F, 0x11, 0x02, 0x4B, 0x8B, 0x74, 0xF7,
    0x50, 0x48, 0x85, 0xF6, 0x0F, 0x85, 0x03, 0xFF, 0xFF, 0xFF, 0xE9, 0x82, 0x07, 0x00, 0x00, 0x48,
    0x8B, 0x42, 0x08, 0x49, 0x89, 0x04, 0xCF, 0xEB, 0xDC, 0x49, 0xC7, 0x04, 0xCF, 0x00, 0x00, 0x00,
    0x00, 0xEB, 0xD2, 0x83, 0xE1, 0x20, 0x0F, 0x84, 0x2D, 0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x76, 0x08,
    0x4B, 0x89, 0x74, 0xF7, 0x50, 0x8B, 0x56, 0x1C, 0xE9, 0xE9, 0xFE, 0xFF, 0xFF, 0x41, 0x0F, 0xB7,
    0x42, 0x20, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x41, 0x8D, 0x71, 0x02, 0x66, 0xC1, 0xE8,
    0x06, 0x83, 0xE0, 0x3F, 0x44, 0x0F, 0xB7, 0x0C, 0x42, 0x89, 0xF2, 0x41, 0xC1, 0xE1, 0x04, 0x41,
    0x0F, 0xAF, 0xD1, 0x83, 0xC2, 0x10, 0xEB, 0x1D, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90,
    0x83, 0xC6, 0x01, 0x89, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x8D, 0x41, 0xFF, 0x31, 0xD0, 0x3D, 0xFF,
    0x0F, 0x00, 0x00, 0x7E, 0xEB, 0x41, 0x0F, 0xB6, 0x42, 0x20, 0x41, 0x0F, 0xB6, 0x50, 0x08, 0x83,
    0xE0, 0x1F, 0x83, 0xC0, 0x01, 0x39, 0xF0, 0x0F, 0x4F, 0xC6, 0x83, 0xE2, 0xE0, 0x83, 0xE8, 0x01,
    0x83, 0xE0, 0x1F, 0x09, 0xD0, 0x41, 0x88, 0x40, 0x08, 0xE9, 0x98, 0xFE, 0xFF, 0xFF, 0x0F, 0xB7,
    0x56, 0x20, 0x66, 0xC1, 0xEA, 0x06, 0x83, 0xE2, 0x3F, 0x8D, 0x4A, 0xF9, 0x83, 0xF9, 0x1F, 0x0F,
    0x86, 0xE1, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xF2, 0x89, 0xC1, 0xF7, 0xD9, 0x21, 0xC1, 0x29, 0xC8,
    0x89, 0x42, 0x18, 0x85, 0xC9, 0x0F, 0x84, 0xA6, 0x06, 0x00, 0x00, 0x89, 0xC8, 0x48, 0x8D, 0x15,
    0x00, 0x00, 0x00, 0x00, 0xF7, 0xD8, 0x21, 0xC8, 0x69, 0xC0, 0x29, 0xE6, 0x6B, 0x07, 0xC1, 0xE8,
    0x1B, 0x0F, 0xBE, 0x04, 0x02, 0x48, 0x83, 0xC4, 0x28, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0xC3, 0x44, 0x89, 0xE0, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x83, 0xE0,
    0x03, 0x0F, 0xB6, 0x1C, 0x02, 0xEB, 0x1B, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0xD1, 0xFB, 0xF6, 0xC3, 0x01, 0x75, 0x1B, 0x8D, 0x04, 0x9D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x98,
    0x48, 0x39, 0xC1, 0x72, 0xEB, 0xEB, 0x0B, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xD1, 0xFB, 0x48, 0x63, 0xC3, 0x49, 0x0F, 0xAF, 0xC5, 0x48, 0x3D, 0xFF, 0xFF, 0x0F, 0x00, 0x77,
    0xEF, 0x48, 0x63, 0xD3, 0x83, 0xFB, 0x01, 0x74, 0x5B, 0x4D, 0x89, 0xE9, 0x4C, 0x0F, 0xAF, 0xCA,
    0x49, 0x8D, 0x41, 0x10, 0x48, 0x3D, 0x00, 0x08, 0x00, 0x00, 0x0F, 0x86, 0x7B, 0x03, 0x00, 0x00,
    0x44, 0x8D, 0x04, 0x9D, 0x00, 0x00, 0x00, 0x00, 0x4D, 0x63, 0xC0, 0x41, 0x8D, 0x44, 0x24, 0xF9,
    0x0F, 0xB6, 0x15, 0x00, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x1F, 0x77, 0x74, 0x48, 0x98, 0x41, 0x0F,
    0xB6, 0xB4, 0x07, 0x50, 0x03, 0x00, 0x00, 0x45, 0x0F, 0xB6, 0x9C, 0x07, 0x70, 0x03, 0x00, 0x00,
    0x85, 0xF6, 0x75, 0x33, 0x31, 0xF6, 0x41, 0x80, 0xFB, 0x63, 0x40, 0x0F, 0x97, 0xC6, 0x41, 0x0F,
    0x96, 0xC2, 0xEB, 0x54, 0x49, 0x8D, 0x45, 0x10, 0x48, 0x3D, 0x00, 0x08, 0x00, 0x00, 0x77, 0x0C,
    0xBA, 0x02, 0x00, 0x00, 0x00, 0xBB, 0x02, 0x00, 0x00, 0x00, 0xEB, 0x8D, 0x4D, 0x89, 0xE9, 0x41,
    0xB8, 0x04, 0x00, 0x00, 0x00, 0xEB, 0xA4, 0x44, 0x0F, 0xB6, 0xD2, 0x41, 0x29, 0xF2, 0x41, 0x83,
    0xFA, 0x09, 0x7F, 0xC0, 0x41, 0x8D, 0x73, 0x01, 0x41, 0x80, 0xFB, 0x63, 0x41, 0xBA, 0x96, 0xFF,
    0xFF, 0xFF, 0x41, 0x0F, 0x43, 0xF2, 0x41, 0x88, 0xB4, 0x07, 0x70, 0x03, 0x00, 0x00, 0xEB, 0xA4,
    0x41, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x31, 0xF6, 0x8D, 0x42, 0x01, 0x80, 0xFA, 0xFF, 0x0F, 0x84,
    0xBD, 0x01, 0x00, 0x00, 0x88, 0x05, 0x00, 0x00, 0x00, 0x00, 0x41, 0xF6, 0xC4, 0x01, 0x0F, 0x85,
    0x0D, 0x02, 0x00, 0x00, 0x41, 0x83, 0xFC, 0x1F, 0x0F, 0x8F, 0xCC, 0x01, 0x00, 0x00, 0x41, 0x8D,
    0x44, 0x24, 0x01, 0x48, 0x98, 0x49, 0x03, 0x8C, 0xC7, 0xD0, 0x01, 0x00, 0x00, 0x4C, 0x39, 0xC1,
    0x73, 0x09, 0x45, 0x84, 0xD2, 0x0F, 0x85, 0xBD, 0x01, 0x00, 0x00, 0x83, 0xFB, 0x07, 0x48, 0x63,
    0xD3, 0x41, 0x0F, 0x9E, 0xC0, 0x49, 0x0F, 0xAF, 0xD5, 0x48, 0xC7, 0xC0, 0xF0, 0xFF, 0xFF, 0xFF,
    0x48, 0x29, 0xD0, 0x25, 0xFF, 0x0F, 0x00, 0x00, 0x4C, 0x8D, 0x54, 0x02, 0x10, 0x85, 0xF6, 0x75,
    0x3D, 0x45, 0x84, 0xC0, 0x74, 0x38, 0x48, 0xC7, 0xC0, 0xEC, 0xFF, 0xFF, 0xFF, 0x49, 0x8D, 0x55,
    0x10, 0x48, 0x29, 0xF8, 0x25, 0xFF, 0x0F, 0x00, 0x00, 0x48, 0x8D, 0x44, 0x07, 0x14, 0x48, 0x39,
    0xD0, 0x72, 0x13, 0x48, 0x3D, 0xFF, 0x3F, 0x00, 0x00, 0x76, 0x13, 0x8D, 0x14, 0x1B, 0x48, 0x63]

noncomputable def bytes1 : List UInt8 :=
  [0xD2, 0x48, 0x39, 0xD1, 0x73, 0x08, 0x49, 0x89, 0xC2, 0xBB, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89,
    0xD6, 0x45, 0x31, 0xC9, 0x31, 0xFF, 0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xB9, 0x22, 0x00, 0x00,
    0x00, 0xBA, 0x03, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x54, 0x24, 0x10, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x8B, 0x54, 0x24, 0x10, 0x48, 0x83, 0xF8, 0xFF, 0x48, 0x89, 0xC6, 0x0F, 0x84, 0xD0, 0x01,
    0x00, 0x00, 0x48, 0x8B, 0x45, 0x20, 0x49, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF, 0x31, 0xD2, 0x44,
    0x8D, 0x43, 0xFF, 0x25, 0xFF, 0x0F, 0x00, 0x00, 0x49, 0x09, 0xC2, 0xB8, 0xF0, 0x0F, 0x00, 0x00,
    0x49, 0xF7, 0xF5, 0x4C, 0x89, 0x55, 0x20, 0x83, 0x05, 0x00, 0x00, 0x00, 0x00, 0x01, 0x83, 0xE8,
    0x01, 0x39, 0xD8, 0x41, 0x0F, 0x4D, 0xC0, 0x31, 0xD2, 0x89, 0xD7, 0x48, 0x63, 0xD3, 0x85, 0xC0,
    0x0F, 0x49, 0xF8, 0xB8, 0x02, 0x00, 0x00, 0x00, 0x4B, 0x01, 0x94, 0xF7, 0xD0, 0x01, 0x00, 0x00,
    0x89, 0xF9, 0x89, 0xC2, 0x48, 0x89, 0x75, 0x10, 0x83, 0xEB, 0x01, 0x41, 0x83, 0xE4, 0x3F, 0xD3,
    0xE2, 0x44, 0x89, 0xC1, 0x83, 0xE3, 0x1F, 0x41, 0xC1, 0xE4, 0x06, 0x83, 0xEA, 0x01, 0xD3, 0xE0,
    0x83, 0xCB, 0x20, 0x89, 0x55, 0x18, 0x8B, 0x55, 0x18, 0x44, 0x09, 0xE3, 0x29, 0xD0, 0x83, 0xE8,
    0x01, 0x89, 0x45, 0x1C, 0x89, 0xF8, 0x48, 0x89, 0x2E, 0x48, 0x8B, 0x4D, 0x10, 0x83, 0xE0, 0x1F,
    0x0F, 0xB6, 0x51, 0x08, 0x83, 0xE2, 0xE0, 0x09, 0xD0, 0x88, 0x41, 0x08, 0x0F, 0xB7, 0x45, 0x20,
    0x66, 0x25, 0x00, 0xF0, 0x09, 0xC3, 0x8B, 0x45, 0x18, 0x66, 0x89, 0x5D, 0x20, 0x83, 0xE8, 0x01,
    0x48, 0x83, 0x7D, 0x08, 0x00, 0x89, 0x45, 0x18, 0x74, 0x01, 0xF4, 0x48, 0x83, 0x7D, 0x00, 0x00,
    0x74, 0x01, 0xF4, 0x49, 0x83, 0xC6, 0x0A, 0x4B, 0x8B, 0x04, 0xF7, 0x48, 0x85, 0xC0, 0x0F, 0x84,
    0xA4, 0x03, 0x00, 0x00, 0x48, 0x89, 0x45, 0x08, 0x48, 0x8B, 0x00, 0x48, 0x89, 0x45, 0x00, 0x48,
    0x89, 0x68, 0x08, 0x48, 0x8B, 0x45, 0x08, 0x48, 0x89, 0x28, 0x31, 0xC0, 0xE9, 0x14, 0xFD, 0xFF,
    0xFF, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x20, 0xEB, 0x0D, 0x66, 0x90,
    0xC6, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x02, 0xC6, 0x40, 0xFF, 0x00, 0x48, 0x39, 0xD0, 0x75, 0xF0,
    0xB8, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x1A, 0xFE, 0xFF, 0xFF, 0x4C, 0x39, 0xC1, 0x0F, 0x82, 0x3F,
    0xFE, 0xFF, 0xFF, 0xE9, 0x43, 0xFE, 0xFF, 0xFF, 0x44, 0x89, 0xE0, 0x83, 0xE0, 0x03, 0x83, 0xF8,
    0x02, 0x74, 0x6F, 0x49, 0x81, 0xF9, 0x00, 0x80, 0x00, 0x00, 0x76, 0x74, 0x41, 0xB8, 0x01, 0x00,
    0x00, 0x00, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xBB, 0x03, 0x00, 0x00, 0x00, 0xE9, 0x24, 0xFE, 0xFF,
    0xFF, 0x4C, 0x39, 0xC1, 0x0F, 0x83, 0x11, 0xFE, 0xFF, 0xFF, 0x45, 0x84, 0xD2, 0x0F, 0x84, 0x08,
    0xFE, 0xFF, 0xFF, 0x44, 0x89, 0xE0, 0x83, 0xE0, 0x03, 0x83, 0xF8, 0x01, 0x0F, 0x85, 0xF9, 0xFD,
    0xFF, 0xFF, 0x49, 0x81, 0xF9, 0x00, 0x80, 0x00, 0x00, 0x0F, 0x86, 0xEC, 0xFD, 0xFF, 0xFF, 0x4B,
    0x8D, 0x54, 0x2D, 0x00, 0x48, 0xC7, 0xC0, 0xF0, 0xFF, 0xFF, 0xFF, 0xBB, 0x02, 0x00, 0x00, 0x00,
    0x48, 0x29, 0xD0, 0x25, 0xFF, 0x0F, 0x00, 0x00, 0x4C, 0x8D, 0x54, 0x02, 0x10, 0xE9, 0xF4, 0xFD,
    0xFF, 0xFF, 0x49, 0x81, 0xF9, 0x00, 0x40, 0x00, 0x00, 0x77, 0x91, 0xE9, 0xBB, 0xFD, 0xFF, 0xFF,
    0x49, 0x81, 0xF9, 0x00, 0x20, 0x00, 0x00, 0x0F, 0x86, 0xAE, 0xFD, 0xFF, 0xFF, 0x41, 0xB8, 0x01,
    0x00, 0x00, 0x00, 0xBA, 0x05, 0x00, 0x00, 0x00, 0xBB, 0x05, 0x00, 0x00, 0x00, 0xE9, 0xA3, 0xFD,
    0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0xC7, 0x45, 0x20, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11,
    0x45, 0x00, 0x0F, 0x11, 0x45, 0x10, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0,
    0x0F, 0x85, 0x07, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x1C, 0x24, 0x0F, 0x11, 0x5D, 0x00, 0x48,
    0x89, 0x2D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x08, 0x01, 0x00, 0x00, 0x4C, 0x89, 0xCF, 0x49, 0x8D,
    0x71, 0x0C, 0x48, 0xC1, 0xEF, 0x04, 0x49, 0x81, 0xF9, 0x90, 0x00, 0x00, 0x00, 0x76, 0x60, 0x48,
    0x8D, 0x4F, 0x01, 0x89, 0xCF, 0x89, 0xC8, 0xD1, 0xEF, 0xC1, 0xE8, 0x02, 0x09, 0xF8, 0x89, 0xC7,
    0xC1, 0xEF, 0x02, 0x09, 0xF8, 0x89, 0xC7, 0xC1, 0xEF, 0x04, 0x09, 0xF8, 0x8D, 0x78, 0x01, 0xF7,
    0xD0, 0x21, 0xF8, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x69, 0xC0, 0x29, 0xE6, 0x6B, 0x07,
    0xC1, 0xE8, 0x1B, 0x0F, 0xBE, 0x04, 0x07, 0x8D, 0x3C, 0x85, 0xFC, 0xFF, 0xFF, 0xFF, 0x8D, 0x47,
    0x01, 0x48, 0x98, 0x45, 0x0F, 0xB7, 0x0C, 0x40, 0x8D, 0x47, 0x02, 0x49, 0x39, 0xC9, 0x0F, 0x42,
    0xF8, 0x48, 0x63, 0xC7, 0x41, 0x0F, 0xB7, 0x04, 0x40, 0x48, 0x39, 0xC8, 0x83, 0xD7, 0x00, 0x48,
    0x89, 0x54, 0x24, 0x18, 0x89, 0x7C, 0x24, 0x10, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x7C, 0x24,
    0x10, 0x48, 0x8B, 0x54, 0x24, 0x18, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x89,
    0xC1, 0x78, 0x3A, 0x48, 0x63, 0xC7, 0x49, 0x8B, 0x7C, 0xC7, 0x50, 0x41, 0x0F, 0xB7, 0x04, 0x40,
    0xC1, 0xE0, 0x04, 0x83, 0xE8, 0x04, 0x89, 0x44, 0x24, 0x10, 0x48, 0x63, 0xF0, 0xF6, 0x47, 0x20,
    0x1F, 0x75, 0x6C, 0x48, 0x81, 0x7F, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x62, 0x48, 0x8B, 0x47,
    0x20, 0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x83, 0xE8, 0x10, 0xEB, 0x67, 0x66, 0x0F, 0xEF,
    0xC0, 0x48, 0xC7, 0x45, 0x20, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x45, 0x00, 0x0F, 0x11, 0x45,
    0x10, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x20, 0x48, 0x89, 0x45,
    0x08, 0x48, 0x8B, 0x00, 0x48, 0x89, 0x45, 0x00, 0x48, 0x89, 0x68, 0x08, 0x48, 0x8B, 0x45, 0x08,
    0x48, 0x89, 0x28, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xE9, 0xE8, 0xFA, 0xFF, 0xFF, 0x66, 0x0F, 0x6F,
    0x24, 0x24, 0x0F, 0x11, 0x65, 0x00, 0x48, 0x89, 0x2D, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xE4, 0x0F,
    0xB7, 0x47, 0x20, 0x66, 0xC1, 0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x41, 0x0F, 0xB7, 0x04, 0x40, 0xC1,
    0xE0, 0x04, 0x48, 0x98, 0x49, 0x89, 0xC0, 0x4C, 0x8B, 0x57, 0x10, 0x49, 0x29, 0xF0, 0x48, 0x63,
    0xF1, 0x48, 0x0F, 0xAF, 0xF0, 0x49, 0x83, 0xE8, 0x04, 0x4D, 0x89, 0xC1, 0x49, 0xC1, 0xE9, 0x04,
    0x49, 0x8D, 0x74, 0x32, 0x10, 0x80, 0x7E, 0xFD, 0x00, 0x4C, 0x8D, 0x54, 0x06, 0xFC, 0x74, 0x50,
    0x0F, 0xB7, 0x46, 0xFE, 0x83, 0xC0, 0x01, 0x0F, 0xB6, 0xC0, 0x80, 0x7E, 0xFC, 0x00, 0x74, 0x01,
    0xF4, 0x4C, 0x63, 0xD8, 0x4D, 0x39, 0xD9, 0x73, 0x40, 0x49, 0xC1, 0xE8, 0x05, 0x4D, 0x09, 0xC8,
    0x4D, 0x89, 0xC3, 0x49, 0xC1, 0xEB, 0x02, 0x4D, 0x09, 0xD8, 0x4D, 0x89, 0xC3, 0x49, 0xC1, 0xEB,
    0x04, 0x4D, 0x09, 0xD8, 0x44, 0x21, 0xC0, 0x4C, 0x63, 0xC0, 0x4D, 0x39, 0xC1, 0x73, 0x1A, 0x44,
    0x29, 0xC8, 0x83, 0xE8, 0x01, 0x4C, 0x63, 0xC0, 0x4D, 0x39, 0xC1, 0x73, 0x0C, 0xF4, 0xEB, 0x0D]

noncomputable def bytes2 : List UInt8 :=
  [0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xB1, 0x85, 0xC0, 0x74, 0x14, 0x66, 0x89, 0x46,
    0xFE, 0xC1, 0xE0, 0x04, 0x48, 0x98, 0xC6, 0x46, 0xFD, 0xE0, 0x48, 0x01, 0xC6, 0xC6, 0x46, 0xFC,
    0x00, 0x48, 0x89, 0xF0, 0x48, 0x2B, 0x47, 0x10, 0x44, 0x8B, 0x5C, 0x24, 0x10, 0x88, 0x4E, 0xFD,
    0x48, 0x83, 0xE8, 0x10, 0x31, 0xFF, 0x48, 0xC1, 0xE8, 0x04, 0x66, 0x89, 0x46, 0xFE, 0x89, 0xC8,
    0x4C, 0x89, 0xD1, 0x48, 0x29, 0xF1, 0x44, 0x29, 0xD9, 0x74, 0x19, 0x89, 0xC8, 0xF7, 0xD8, 0x48,
    0x98, 0x41, 0xC6, 0x04, 0x02, 0x00, 0x83, 0xF9, 0x04, 0x7F, 0x2E, 0x89, 0xCF, 0x0F, 0xB6, 0x46,
    0xFD, 0xC1, 0xE7, 0x05, 0x83, 0xE0, 0x1F, 0x48, 0x8D, 0x4E, 0x0C, 0x01, 0xF8, 0x88, 0x46, 0xFD,
    0x48, 0x81, 0x65, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x0F, 0xB6, 0x46, 0xFD, 0x83, 0xE0, 0x1F, 0x83,
    0xC8, 0xC0, 0x88, 0x46, 0xFD, 0x31, 0xC0, 0xEB, 0x20, 0x41, 0x89, 0x4A, 0xFC, 0xBF, 0xA0, 0xFF,
    0xFF, 0xFF, 0x41, 0xC6, 0x42, 0xFB, 0x00, 0x0F, 0xB6, 0x46, 0xFD, 0xEB, 0xC7, 0x0F, 0x1F, 0x00,
    0xC6, 0x01, 0x00, 0x83, 0xC0, 0x01, 0x4C, 0x01, 0xE9, 0x39, 0xC3, 0x7D, 0xF3, 0x8D, 0x7B, 0xFF,
    0x41, 0x89, 0xF8, 0xE9, 0xCB, 0xFB, 0xFF, 0xFF, 0x66, 0x0F, 0x6F, 0x14, 0x24, 0x0F, 0x11, 0x55,
    0x00, 0x4B, 0x89, 0x2C, 0xF7, 0xE9, 0x60, 0xFC, 0xFF, 0xFF, 0xC7, 0x46, 0x18, 0x00, 0x00, 0x00,
    0x00, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7C, 0x24, 0x10, 0x47, 0x0F, 0xB7,
    0x2C, 0x70, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x48, 0x0F, 0x6E, 0xC8, 0x41, 0xC1, 0xE5, 0x04,
    0x48, 0x89, 0xC5, 0x66, 0x0F, 0x6C, 0xC9, 0x4D, 0x63, 0xED, 0x0F, 0x29, 0x0C, 0x24, 0x48, 0x85,
    0xC0, 0x0F, 0x84, 0x4C, 0xFE, 0xFF, 0xFF, 0x41, 0x83, 0xFC, 0x08, 0x4B, 0x8B, 0x8C, 0xF7, 0xD0,
    0x01, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x10, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F,
    0x8F, 0x2F, 0xF9, 0xFF, 0xFF, 0x4B, 0x8D, 0x14, 0x76, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x01, 0xD0, 0x0F, 0xB6, 0x18, 0x8D, 0x14, 0x9D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0xD2,
    0x48, 0x39, 0xD1, 0x0F, 0x83, 0x68, 0xF9, 0xFF, 0xFF, 0x0F, 0xB6, 0x58, 0x01, 0x8D, 0x14, 0x9D,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0xD2, 0x48, 0x39, 0xD1, 0x0F, 0x83, 0x51, 0xF9, 0xFF, 0xFF,
    0x0F, 0xB6, 0x58, 0x02, 0xE9, 0x48, 0xF9, 0xFF, 0xFF]

noncomputable def instrs0 : List (Nat × Nat) :=
  [(0x0, 2), (0x2, 7), (0x9, 2), (0xb, 3), (0xe, 3), (0x11, 2), (0x13, 4), (0x17, 2), (0x19, 3),
    (0x1c, 1), (0x1d, 1), (0x1e, 4), (0x22, 4), (0x26, 3), (0x29, 6), (0x2f, 3), (0x32, 2),
    (0x34, 6), (0x3a, 3), (0x3d, 4), (0x41, 2), (0x43, 6), (0x49, 4), (0x4d, 4), (0x51, 5),
    (0x56, 3), (0x59, 2), (0x5b, 3), (0x5e, 2), (0x60, 6), (0x66, 4), (0x6a, 5), (0x6f, 5),
    (0x74, 2), (0x76, 3), (0x79, 3), (0x7c, 4), (0x80, 2), (0x82, 2), (0x84, 4), (0x88, 3),
    (0x8b, 6), (0x91, 5), (0x96, 3), (0x99, 3), (0x9c, 2), (0x9e, 2), (0xa0, 1), (0xa1, 4),
    (0xa5, 6), (0xab, 4), (0xaf, 4), (0xb3, 3), (0xb6, 4), (0xba, 3), (0xbd, 3), (0xc0, 2),
    (0xc2, 2), (0xc4, 3), (0xc7, 5), (0xcc, 2), (0xce, 2), (0xd0, 3), (0xd3, 2), (0xd5, 3),
    (0xd8, 6), (0xde, 1), (0xf6, 3), (0xf9, 3), (0xfc, 9), (0x105, 2), (0x107, 6), (0x10d, 3),
    (0x110, 8), (0x118, 5), (0x11d, 3), (0x120, 2), (0x122, 3), (0x125, 4), (0x129, 3), (0x12c, 3),
    (0x12f, 4), (0x133, 2), (0x135, 4), (0x139, 3), (0x13c, 5), (0x141, 3), (0x144, 6), (0x14a, 5),
    (0x14f, 4), (0x153, 4), (0x157, 2), (0x159, 8), (0x161, 2), (0x163, 3), (0x166, 6), (0x16c, 4),
    (0x170, 5), (0x175, 3), (0x178, 5), (0x17d, 5), (0x182, 7), (0x189, 4), (0x18d, 4), (0x191, 3),
    (0x194, 5), (0x199, 2), (0x19b, 4), (0x19f, 4), (0x1a3, 3), (0x1a6, 2), (0x1c0, 3), (0x1c3, 2),
    (0x1c5, 4), (0x1c9, 3), (0x1cc, 2), (0x1ce, 5), (0x1d3, 2), (0x1d5, 5), (0x1da, 5), (0x1df, 3),
    (0x1e2, 3), (0x1e5, 2), (0x1e7, 3), (0x1ea, 3), (0x1ed, 3), (0x1f0, 3), (0x1f3, 2), (0x1f5, 4),
    (0x1f9, 5), (0x1fe, 4), (0x202, 4), (0x206, 3), (0x209, 3), (0x20c, 3), (0x20f, 6), (0x215, 3),
    (0x218, 2), (0x21a, 2), (0x21c, 2), (0x21e, 2), (0x220, 3), (0x223, 2), (0x225, 6), (0x22b, 2),
    (0x22d, 7), (0x234, 2), (0x236, 2), (0x238, 6), (0x23e, 3), (0x241, 4), (0x245, 4), (0x249, 1),
    (0x24a, 1), (0x24b, 2), (0x24d, 2), (0x24f, 2), (0x251, 2), (0x253, 1), (0x254, 3), (0x257, 7),
    (0x25e, 3), (0x261, 4), (0x265, 2), (0x280, 2), (0x282, 3), (0x285, 2), (0x287, 7), (0x28e, 2),
    (0x290, 3), (0x293, 2), (0x295, 2), (0x2a0, 2), (0x2a2, 3), (0x2a5, 4), (0x2a9, 6), (0x2af, 2),
    (0x2b1, 3), (0x2b4, 3), (0x2b7, 2), (0x2b9, 3), (0x2bc, 4), (0x2c0, 4), (0x2c4, 6), (0x2ca, 6),
    (0x2d0, 8), (0x2d8, 3), (0x2db, 5), (0x2e0, 7), (0x2e7, 3), (0x2ea, 2), (0x2ec, 2), (0x2ee, 9),
    (0x2f7, 9), (0x300, 2), (0x302, 2), (0x304, 2), (0x306, 4), (0x30a, 4), (0x30e, 4), (0x312, 2),
    (0x314, 4), (0x318, 6), (0x31e, 2), (0x320, 5), (0x325, 5), (0x32a, 2), (0x32c, 3), (0x32f, 6),
    (0x335, 2), (0x337, 4), (0x33b, 3), (0x33e, 4), (0x342, 2), (0x344, 4), (0x348, 4), (0x34c, 6),
    (0x352, 4), (0x356, 8), (0x35e, 2), (0x360, 6), (0x366, 2), (0x368, 3), (0x36b, 3), (0x36e, 6),
    (0x374, 6), (0x37a, 4), (0x37e, 6), (0x384, 4), (0x388, 6), (0x38e, 5), (0x393, 2), (0x395, 8),
    (0x39d, 3), (0x3a0, 2), (0x3a2, 3), (0x3a5, 6), (0x3ab, 3), (0x3ae, 3), (0x3b1, 4), (0x3b5, 4),
    (0x3b9, 7), (0x3c0, 3), (0x3c3, 5), (0x3c8, 5), (0x3cd, 2), (0x3cf, 2), (0x3d1, 3), (0x3d4, 2),
    (0x3d6, 7), (0x3dd, 4), (0x3e1, 3), (0x3e4, 5), (0x3e9, 5), (0x3ee, 3), (0x3f1, 2), (0x3f3, 6),
    (0x3f9, 2), (0x3fb, 3), (0x3fe, 3), (0x401, 3), (0x404, 2), (0x406, 3), (0x409, 5), (0x40e, 3),
    (0x411, 3), (0x414, 2), (0x416, 6), (0x41c, 5), (0x421, 5), (0x426, 5), (0x42b, 5), (0x430, 5),
    (0x435, 4), (0x439, 3), (0x43c, 6), (0x442, 4), (0x446, 7), (0x44d, 2), (0x44f, 4), (0x453, 5),
    (0x458, 3), (0x45b, 5), (0x460, 3), (0x463, 4), (0x467, 7), (0x46e, 3), (0x471, 2), (0x473, 4),
    (0x477, 2), (0x479, 2), (0x47b, 3), (0x47e, 2), (0x480, 3), (0x483, 5), (0x488, 8), (0x490, 2),
    (0x492, 2), (0x494, 4), (0x498, 3), (0x49b, 4), (0x49f, 2), (0x4a1, 3), (0x4a4, 3), (0x4a7, 4),
    (0x4ab, 3), (0x4ae, 2), (0x4b0, 3), (0x4b3, 3), (0x4b6, 3), (0x4b9, 3), (0x4bc, 2), (0x4be, 3),
    (0x4c1, 3), (0x4c4, 2), (0x4c6, 3), (0x4c9, 4), (0x4cd, 3), (0x4d0, 4), (0x4d4, 3), (0x4d7, 2),
    (0x4d9, 3), (0x4dc, 4), (0x4e0, 4), (0x4e4, 2), (0x4e6, 3), (0x4e9, 4), (0x4ed, 3), (0x4f0, 5),
    (0x4f5, 3), (0x4f8, 2), (0x4fa, 1), (0x4fb, 5), (0x500, 2), (0x502, 1), (0x503, 4), (0x507, 4),
    (0x50b, 3), (0x50e, 6), (0x514, 4), (0x518, 3), (0x51b, 4), (0x51f, 4), (0x523, 4), (0x527, 3),
    (0x52a, 2), (0x52c, 5), (0x531, 7), (0x538, 4), (0x53c, 2), (0x540, 3), (0x543, 4), (0x547, 4),
    (0x54b, 3), (0x54e, 2), (0x550, 5), (0x555, 5), (0x55a, 3), (0x55d, 6), (0x563, 5), (0x568, 3),
    (0x56b, 3), (0x56e, 3), (0x571, 2), (0x573, 7), (0x57a, 2), (0x57c, 6), (0x582, 5), (0x587, 5),
    (0x58c, 5), (0x591, 3), (0x594, 6), (0x59a, 3), (0x59d, 6), (0x5a3, 3), (0x5a6, 3), (0x5a9, 3),
    (0x5ac, 6), (0x5b2, 7), (0x5b9, 6), (0x5bf, 5), (0x5c4, 7), (0x5cb, 5), (0x5d0, 3), (0x5d3, 5),
    (0x5d8, 5), (0x5dd, 5), (0x5e2, 7), (0x5e9, 2), (0x5eb, 5), (0x5f0, 7), (0x5f7, 6), (0x5fd, 6),
    (0x603, 5), (0x608, 5), (0x60d, 5), (0x612, 4), (0x616, 8), (0x61e, 4), (0x622, 4), (0x626, 7),
    (0x62d, 3), (0x630, 6), (0x636, 5), (0x63b, 4), (0x63f, 7), (0x646, 5), (0x64b, 3), (0x64e, 4),
    (0x652, 4), (0x656, 7), (0x65d, 2), (0x65f, 4), (0x663, 2), (0x665, 2), (0x667, 2), (0x669, 3),
    (0x66c, 2), (0x66e, 2), (0x670, 3), (0x673, 2), (0x675, 2), (0x677, 3), (0x67a, 2), (0x67c, 3),
    (0x67f, 2), (0x681, 2), (0x683, 7), (0x68a, 6), (0x690, 3), (0x693, 4), (0x697, 7), (0x69e, 3),
    (0x6a1, 2), (0x6a3, 5), (0x6a8, 3), (0x6ab, 3), (0x6ae, 3), (0x6b1, 3), (0x6b4, 5), (0x6b9, 3),
    (0x6bc, 3), (0x6bf, 5), (0x6c4, 4), (0x6c8, 5), (0x6cd, 4), (0x6d1, 5), (0x6d6, 7), (0x6dd, 2),
    (0x6df, 2), (0x6e1, 2), (0x6e3, 3), (0x6e6, 5), (0x6eb, 5), (0x6f0, 3), (0x6f3, 3), (0x6f6, 4),
    (0x6fa, 3), (0x6fd, 4), (0x701, 2), (0x703, 8), (0x70b, 2), (0x70d, 4), (0x711, 6), (0x717, 4),
    (0x71b, 2), (0x71d, 4), (0x721, 8), (0x729, 4), (0x72d, 4), (0x731, 7), (0x738, 3), (0x73b, 2),
    (0x73d, 4), (0x741, 3), (0x744, 4), (0x748, 4), (0x74c, 4), (0x750, 3), (0x753, 5), (0x758, 5),
    (0x75d, 5), (0x762, 4), (0x766, 7), (0x76d, 2), (0x76f, 4), (0x773, 4), (0x777, 3), (0x77a, 5),
    (0x77f, 3), (0x782, 2), (0x784, 3), (0x787, 4), (0x78b, 3), (0x78e, 3), (0x791, 4), (0x795, 4),
    (0x799, 3), (0x79c, 4), (0x7a0, 5), (0x7a5, 4), (0x7a9, 5), (0x7ae, 2), (0x7b0, 4), (0x7b4, 3),
    (0x7b7, 3), (0x7ba, 4), (0x7be, 2), (0x7c0, 1), (0x7c1, 3), (0x7c4, 3), (0x7c7, 2)]

noncomputable def instrs1 : List (Nat × Nat) :=
  [(0x7c9, 4), (0x7cd, 3), (0x7d0, 3), (0x7d3, 4), (0x7d7, 3), (0x7da, 3), (0x7dd, 4), (0x7e1, 3),
    (0x7e4, 3), (0x7e7, 3), (0x7ea, 3), (0x7ed, 2), (0x7ef, 3), (0x7f2, 3), (0x7f5, 3), (0x7f8, 3),
    (0x7fb, 2), (0x7fd, 1), (0x800, 7), (0x807, 2), (0x809, 2), (0x80b, 2), (0x80d, 4), (0x811, 3),
    (0x814, 2), (0x816, 4), (0x81a, 3), (0x81d, 4), (0x821, 3), (0x824, 4), (0x828, 5), (0x82d, 3),
    (0x830, 4), (0x834, 2), (0x836, 4), (0x83a, 4), (0x83e, 2), (0x840, 3), (0x843, 3), (0x846, 3),
    (0x849, 2), (0x84b, 2), (0x84d, 2), (0x84f, 2), (0x851, 5), (0x856, 3), (0x859, 2), (0x85b, 2),
    (0x85d, 4), (0x861, 3), (0x864, 3), (0x867, 4), (0x86b, 2), (0x86d, 3), (0x870, 8), (0x878, 4),
    (0x87c, 3), (0x87f, 3), (0x882, 3), (0x885, 2), (0x887, 2), (0x889, 4), (0x88d, 5), (0x892, 5),
    (0x897, 4), (0x89b, 2), (0x8a0, 3), (0x8a3, 3), (0x8a6, 3), (0x8a9, 2), (0x8ab, 2), (0x8ad, 3),
    (0x8b0, 3), (0x8b3, 5), (0x8b8, 5), (0x8bd, 4), (0x8c1, 4), (0x8c5, 5), (0x8d1, 7), (0x8d8, 5),
    (0x8dd, 5), (0x8e2, 5), (0x8e7, 5), (0x8ec, 4), (0x8f0, 3), (0x8f3, 4), (0x8f7, 3), (0x8fa, 4),
    (0x8fe, 3), (0x901, 6), (0x907, 4), (0x90b, 8), (0x913, 5), (0x918, 7), (0x91f, 6), (0x925, 4),
    (0x929, 7), (0x930, 3), (0x933, 3), (0x936, 7), (0x93d, 3), (0x940, 3), (0x943, 6), (0x949, 4),
    (0x94d, 7), (0x954, 3), (0x957, 3), (0x95a, 6), (0x960, 4), (0x964, 5)]

noncomputable def offsets0 : NatTable :=
  (.node 0x2 (.node 0xb (.node 0x17 (.node 0x2f (.node 0x6a (.node 0xd3 (.node 0x1f3 (.node 0x3f1
    (.node 0x7c7 .nil .nil) .nil) (.node 0x5d0 .nil .nil)) (.node 0x2ec (.node 0x4d4
    (.node 0x892 .nil .nil) .nil) (.node 0x6d6 .nil .nil))) (.node 0x166 (.node 0x254 (.node 0x471
    (.node 0x82d .nil .nil) .nil) (.node 0x667 .nil .nil)) (.node 0x36b (.node 0x543
    (.node 0x925 .nil .nil) .nil) (.node 0x753 .nil .nil)))) (.node 0xa0 (.node 0x129 (.node 0x225
    (.node 0x42b (.node 0x7f8 .nil .nil) .nil) (.node 0x622 .nil .nil)) (.node 0x32c (.node 0x503
    (.node 0x8d8 .nil .nil) .nil) (.node 0x711 .nil .nil))) (.node 0x1c0 (.node 0x2a9 (.node 0x4a4
    (.node 0x85b .nil .nil) .nil) (.node 0x697 .nil .nil)) (.node 0x3b1 (.node 0x582 .nil .nil)
    (.node 0x791 .nil .nil))))) (.node 0x4d (.node 0x84 (.node 0x107 (.node 0x20f (.node 0x409
    (.node 0x7e1 .nil .nil) .nil) (.node 0x5f7 .nil .nil)) (.node 0x30e (.node 0x4ed
    (.node 0x8ad .nil .nil) .nil) (.node 0x6f3 .nil .nil))) (.node 0x18d (.node 0x287 (.node 0x488
    (.node 0x846 .nil .nil) .nil) (.node 0x67a .nil .nil)) (.node 0x393 (.node 0x563
    (.node 0x949 .nil .nil) .nil) (.node 0x777 .nil .nil)))) (.node 0xbd (.node 0x144 (.node 0x245
    (.node 0x44f (.node 0x811 .nil .nil) .nil) (.node 0x64b .nil .nil)) (.node 0x348 (.node 0x523
    (.node 0x8fa .nil .nil) .nil) (.node 0x738 .nil .nil))) (.node 0x1da (.node 0x2c4 (.node 0x4bc
    (.node 0x878 .nil .nil) .nil) (.node 0x6b4 .nil .nil)) (.node 0x3d1 (.node 0x5a6 .nil .nil)
    (.node 0x7b0 .nil .nil)))))) (.node 0x1e (.node 0x3d (.node 0x79 (.node 0xf6 (.node 0x202
    (.node 0x3fe (.node 0x7d3 .nil .nil) .nil) (.node 0x5e2 .nil .nil)) (.node 0x302 (.node 0x4e0
    (.node 0x8a3 .nil .nil) .nil) (.node 0x6e3 .nil .nil))) (.node 0x178 (.node 0x265 (.node 0x47b
    (.node 0x83a .nil .nil) .nil) (.node 0x670 .nil .nil)) (.node 0x37e (.node 0x550
    (.node 0x936 .nil .nil) .nil) (.node 0x766 .nil .nil)))) (.node 0xaf (.node 0x135 (.node 0x236
    (.node 0x43c (.node 0x807 .nil .nil) .nil) (.node 0x636 .nil .nil)) (.node 0x33b (.node 0x514
    (.node 0x8ec .nil .nil) .nil) (.node 0x721 .nil .nil))) (.node 0x1cc (.node 0x2b7 (.node 0x4b0
    (.node 0x867 .nil .nil) .nil) (.node 0x6a8 .nil .nil)) (.node 0x3c3 (.node 0x594 .nil .nil)
    (.node 0x7a0 .nil .nil))))) (.node 0x5b (.node 0x96 (.node 0x11d (.node 0x21c (.node 0x416
    (.node 0x7ed .nil .nil) .nil) (.node 0x60d .nil .nil)) (.node 0x31e (.node 0x4fa
    (.node 0x8bd .nil .nil) .nil) (.node 0x701 .nil .nil))) (.node 0x19b (.node 0x295 (.node 0x498
    (.node 0x84f .nil .nil) .nil) (.node 0x683 .nil .nil)) (.node 0x3a2 (.node 0x571
    (.node 0x95a .nil .nil) .nil) (.node 0x784 .nil .nil)))) (.node 0xc7 (.node 0x157 (.node 0x24d
    (.node 0x460 (.node 0x81d .nil .nil) .nil) (.node 0x65d .nil .nil)) (.node 0x35e (.node 0x531
    (.node 0x90b .nil .nil) .nil) (.node 0x744 .nil .nil))) (.node 0x1e7 (.node 0x2db (.node 0x4c6
    (.node 0x885 .nil .nil) .nil) (.node 0x6c4 .nil .nil)) (.node 0x3e1 (.node 0x5b9 .nil .nil)
    (.node 0x7be .nil .nil))))))) (.node 0x11 (.node 0x1c (.node 0x34 (.node 0x74 (.node 0xd8
    (.node 0x1f9 (.node 0x3f9 (.node 0x7cd .nil .nil) .nil) (.node 0x5d8 .nil .nil)) (.node 0x2f7
    (.node 0x4d9 (.node 0x89b .nil .nil) .nil) (.node 0x6df .nil .nil))) (.node 0x170 (.node 0x25e
    (.node 0x477 (.node 0x834 .nil .nil) .nil) (.node 0x66c .nil .nil)) (.node 0x374 (.node 0x54b
    (.node 0x930 .nil .nil) .nil) (.node 0x75d .nil .nil)))) (.node 0xa5 (.node 0x12f (.node 0x22d
    (.node 0x435 (.node 0x7fd .nil .nil) .nil) (.node 0x62d .nil .nil)) (.node 0x335 (.node 0x50b
    (.node 0x8e2 .nil .nil) .nil) (.node 0x71b .nil .nil))) (.node 0x1c5 (.node 0x2b1 (.node 0x4ab
    (.node 0x861 .nil .nil) .nil) (.node 0x6a1 .nil .nil)) (.node 0x3b9 (.node 0x58c .nil .nil)
    (.node 0x799 .nil .nil))))) (.node 0x56 (.node 0x8b (.node 0x110 (.node 0x218 (.node 0x411
    (.node 0x7e7 .nil .nil) .nil) (.node 0x603 .nil .nil)) (.node 0x314 (.node 0x4f5
    (.node 0x8b3 .nil .nil) .nil) (.node 0x6fa .nil .nil))) (.node 0x194 (.node 0x290 (.node 0x492
    (.node 0x84b .nil .nil) .nil) (.node 0x67f .nil .nil)) (.node 0x39d (.node 0x56b
    (.node 0x954 .nil .nil) .nil) (.node 0x77f .nil .nil)))) (.node 0xc2 (.node 0x14f (.node 0x24a
    (.node 0x458 (.node 0x816 .nil .nil) .nil) (.node 0x652 .nil .nil)) (.node 0x352 (.node 0x52a
    (.node 0x901 .nil .nil) .nil) (.node 0x73d .nil .nil))) (.node 0x1e2 (.node 0x2d0 (.node 0x4c1
    (.node 0x87f .nil .nil) .nil) (.node 0x6bc .nil .nil)) (.node 0x3d6 (.node 0x5ac .nil .nil)
    (.node 0x7b7 .nil .nil)))))) (.node 0x26 (.node 0x43 (.node 0x80 (.node 0xfc (.node 0x209
    (.node 0x404 (.node 0x7da .nil .nil) .nil) (.node 0x5eb .nil .nil)) (.node 0x306 (.node 0x4e6
    (.node 0x8a9 .nil .nil) .nil) (.node 0x6eb .nil .nil))) (.node 0x182 (.node 0x282 (.node 0x480
    (.node 0x840 .nil .nil) .nil) (.node 0x675 .nil .nil)) (.node 0x388 (.node 0x55a
    (.node 0x940 .nil .nil) .nil) (.node 0x76f .nil .nil)))) (.node 0xb6 (.node 0x13c (.node 0x23e
    (.node 0x446 (.node 0x80b .nil .nil) .nil) (.node 0x63f .nil .nil)) (.node 0x342 (.node 0x51b
    (.node 0x8f3 .nil .nil) .nil) (.node 0x72d .nil .nil))) (.node 0x1d3 (.node 0x2bc (.node 0x4b6
    (.node 0x86d .nil .nil) .nil) (.node 0x6ae .nil .nil)) (.node 0x3cd (.node 0x59d .nil .nil)
    (.node 0x7a9 .nil .nil))))) (.node 0x60 (.node 0x9c (.node 0x122 (.node 0x220 (.node 0x421
    (.node 0x7f2 .nil .nil) .nil) (.node 0x616 .nil .nil)) (.node 0x325 (.node 0x500
    (.node 0x8c5 .nil .nil) .nil) (.node 0x70b .nil .nil))) (.node 0x1a3 (.node 0x2a2 (.node 0x49f
    (.node 0x856 .nil .nil) .nil) (.node 0x690 .nil .nil)) (.node 0x3ab (.node 0x57a
    (.node 0x964 .nil .nil) .nil) (.node 0x78b .nil .nil)))) (.node 0xce (.node 0x161 (.node 0x251
    (.node 0x467 (.node 0x824 .nil .nil) .nil) (.node 0x663 .nil .nil)) (.node 0x366 (.node 0x53c
    (.node 0x918 .nil .nil) .nil) (.node 0x74c .nil .nil))) (.node 0x1ed (.node 0x2e7 (.node 0x4cd
    (.node 0x889 .nil .nil) .nil) (.node 0x6cd .nil .nil)) (.node 0x3e9 (.node 0x5c4 .nil .nil)
    (.node 0x7c1 .nil .nil))))))))

noncomputable def offsets1 : NatTable :=
  (.node 0x9 (.node 0xe (.node 0x19 (.node 0x32 (.node 0x6f (.node 0xd5 (.node 0x1f5 (.node 0x3f3
    (.node 0x7c9 .nil .nil) .nil) (.node 0x5d3 .nil .nil)) (.node 0x2ee (.node 0x4d7
    (.node 0x897 .nil .nil) .nil) (.node 0x6dd .nil .nil))) (.node 0x16c (.node 0x257 (.node 0x473
    (.node 0x830 .nil .nil) .nil) (.node 0x669 .nil .nil)) (.node 0x36e (.node 0x547
    (.node 0x929 .nil .nil) .nil) (.node 0x758 .nil .nil)))) (.node 0xa1 (.node 0x12c (.node 0x22b
    (.node 0x430 (.node 0x7fb .nil .nil) .nil) (.node 0x626 .nil .nil)) (.node 0x32f (.node 0x507
    (.node 0x8dd .nil .nil) .nil) (.node 0x717 .nil .nil))) (.node 0x1c3 (.node 0x2af (.node 0x4a7
    (.node 0x85d .nil .nil) .nil) (.node 0x69e .nil .nil)) (.node 0x3b5 (.node 0x587 .nil .nil)
    (.node 0x795 .nil .nil))))) (.node 0x51 (.node 0x88 (.node 0x10d (.node 0x215 (.node 0x40e
    (.node 0x7e4 .nil .nil) .nil) (.node 0x5fd .nil .nil)) (.node 0x312 (.node 0x4f0
    (.node 0x8b0 .nil .nil) .nil) (.node 0x6f6 .nil .nil))) (.node 0x191 (.node 0x28e (.node 0x490
    (.node 0x849 .nil .nil) .nil) (.node 0x67c .nil .nil)) (.node 0x395 (.node 0x568
    (.node 0x94d .nil .nil) .nil) (.node 0x77a .nil .nil)))) (.node 0xc0 (.node 0x14a (.node 0x249
    (.node 0x453 (.node 0x814 .nil .nil) .nil) (.node 0x64e .nil .nil)) (.node 0x34c (.node 0x527
    (.node 0x8fe .nil .nil) .nil) (.node 0x73b .nil .nil))) (.node 0x1df (.node 0x2ca (.node 0x4be
    (.node 0x87c .nil .nil) .nil) (.node 0x6b9 .nil .nil)) (.node 0x3d4 (.node 0x5a9 .nil .nil)
    (.node 0x7b4 .nil .nil)))))) (.node 0x22 (.node 0x41 (.node 0x7c (.node 0xf9 (.node 0x206
    (.node 0x401 (.node 0x7d7 .nil .nil) .nil) (.node 0x5e9 .nil .nil)) (.node 0x304 (.node 0x4e4
    (.node 0x8a6 .nil .nil) .nil) (.node 0x6e6 .nil .nil))) (.node 0x17d (.node 0x280 (.node 0x47e
    (.node 0x83e .nil .nil) .nil) (.node 0x673 .nil .nil)) (.node 0x384 (.node 0x555
    (.node 0x93d .nil .nil) .nil) (.node 0x76d .nil .nil)))) (.node 0xb3 (.node 0x139 (.node 0x238
    (.node 0x442 (.node 0x809 .nil .nil) .nil) (.node 0x63b .nil .nil)) (.node 0x33e (.node 0x518
    (.node 0x8f0 .nil .nil) .nil) (.node 0x729 .nil .nil))) (.node 0x1ce (.node 0x2b9 (.node 0x4b3
    (.node 0x86b .nil .nil) .nil) (.node 0x6ab .nil .nil)) (.node 0x3c8 (.node 0x59a .nil .nil)
    (.node 0x7a5 .nil .nil))))) (.node 0x5e (.node 0x99 (.node 0x120 (.node 0x21e (.node 0x41c
    (.node 0x7ef .nil .nil) .nil) (.node 0x612 .nil .nil)) (.node 0x320 (.node 0x4fb
    (.node 0x8c1 .nil .nil) .nil) (.node 0x703 .nil .nil))) (.node 0x19f (.node 0x2a0 (.node 0x49b
    (.node 0x851 .nil .nil) .nil) (.node 0x68a .nil .nil)) (.node 0x3a5 (.node 0x573
    (.node 0x960 .nil .nil) .nil) (.node 0x787 .nil .nil)))) (.node 0xcc (.node 0x159 (.node 0x24f
    (.node 0x463 (.node 0x821 .nil .nil) .nil) (.node 0x65f .nil .nil)) (.node 0x360 (.node 0x538
    (.node 0x913 .nil .nil) .nil) (.node 0x748 .nil .nil))) (.node 0x1ea (.node 0x2e0 (.node 0x4c9
    (.node 0x887 .nil .nil) .nil) (.node 0x6c8 .nil .nil)) (.node 0x3e4 (.node 0x5bf .nil .nil)
    (.node 0x7c0 .nil .nil))))))) (.node 0x13 (.node 0x1d (.node 0x3a (.node 0x76 (.node 0xde
    (.node 0x1fe (.node 0x3fb (.node 0x7d0 .nil .nil) .nil) (.node 0x5dd .nil .nil)) (.node 0x300
    (.node 0x4dc (.node 0x8a0 .nil .nil) .nil) (.node 0x6e1 .nil .nil))) (.node 0x175 (.node 0x261
    (.node 0x479 (.node 0x836 .nil .nil) .nil) (.node 0x66e .nil .nil)) (.node 0x37a (.node 0x54e
    (.node 0x933 .nil .nil) .nil) (.node 0x762 .nil .nil)))) (.node 0xab (.node 0x133 (.node 0x234
    (.node 0x439 (.node 0x800 .nil .nil) .nil) (.node 0x630 .nil .nil)) (.node 0x337 (.node 0x50e
    (.node 0x8e7 .nil .nil) .nil) (.node 0x71d .nil .nil))) (.node 0x1c9 (.node 0x2b4 (.node 0x4ae
    (.node 0x864 .nil .nil) .nil) (.node 0x6a3 .nil .nil)) (.node 0x3c0 (.node 0x591 .nil .nil)
    (.node 0x79c .nil .nil))))) (.node 0x59 (.node 0x91 (.node 0x118 (.node 0x21a (.node 0x414
    (.node 0x7ea .nil .nil) .nil) (.node 0x608 .nil .nil)) (.node 0x318 (.node 0x4f8
    (.node 0x8b8 .nil .nil) .nil) (.node 0x6fd .nil .nil))) (.node 0x199 (.node 0x293 (.node 0x494
    (.node 0x84d .nil .nil) .nil) (.node 0x681 .nil .nil)) (.node 0x3a0 (.node 0x56e
    (.node 0x957 .nil .nil) .nil) (.node 0x782 .nil .nil)))) (.node 0xc4 (.node 0x153 (.node 0x24b
    (.node 0x45b (.node 0x81a .nil .nil) .nil) (.node 0x656 .nil .nil)) (.node 0x356 (.node 0x52c
    (.node 0x907 .nil .nil) .nil) (.node 0x741 .nil .nil))) (.node 0x1e5 (.node 0x2d8 (.node 0x4c4
    (.node 0x882 .nil .nil) .nil) (.node 0x6bf .nil .nil)) (.node 0x3dd (.node 0x5b2 .nil .nil)
    (.node 0x7ba .nil .nil)))))) (.node 0x29 (.node 0x49 (.node 0x82 (.node 0x105 (.node 0x20c
    (.node 0x406 (.node 0x7dd .nil .nil) .nil) (.node 0x5f0 .nil .nil)) (.node 0x30a (.node 0x4e9
    (.node 0x8ab .nil .nil) .nil) (.node 0x6f0 .nil .nil))) (.node 0x189 (.node 0x285 (.node 0x483
    (.node 0x843 .nil .nil) .nil) (.node 0x677 .nil .nil)) (.node 0x38e (.node 0x55d
    (.node 0x943 .nil .nil) .nil) (.node 0x773 .nil .nil)))) (.node 0xba (.node 0x141 (.node 0x241
    (.node 0x44d (.node 0x80d .nil .nil) .nil) (.node 0x646 .nil .nil)) (.node 0x344 (.node 0x51f
    (.node 0x8f7 .nil .nil) .nil) (.node 0x731 .nil .nil))) (.node 0x1d5 (.node 0x2c0 (.node 0x4b9
    (.node 0x870 .nil .nil) .nil) (.node 0x6b1 .nil .nil)) (.node 0x3cf (.node 0x5a3 .nil .nil)
    (.node 0x7ae .nil .nil))))) (.node 0x66 (.node 0x9e (.node 0x125 (.node 0x223 (.node 0x426
    (.node 0x7f5 .nil .nil) .nil) (.node 0x61e .nil .nil)) (.node 0x32a (.node 0x502
    (.node 0x8d1 .nil .nil) .nil) (.node 0x70d .nil .nil))) (.node 0x1a6 (.node 0x2a5 (.node 0x4a1
    (.node 0x859 .nil .nil) .nil) (.node 0x693 .nil .nil)) (.node 0x3ae (.node 0x57c .nil .nil)
    (.node 0x78e .nil .nil)))) (.node 0xd0 (.node 0x163 (.node 0x253 (.node 0x46e
    (.node 0x828 .nil .nil) .nil) (.node 0x665 .nil .nil)) (.node 0x368 (.node 0x540
    (.node 0x91f .nil .nil) .nil) (.node 0x750 .nil .nil))) (.node 0x1f0 (.node 0x2ea (.node 0x4d0
    (.node 0x88d .nil .nil) .nil) (.node 0x6d1 .nil .nil)) (.node 0x3ee (.node 0x5cb .nil .nil)
    (.node 0x7c4 .nil .nil))))))))

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2].flatten
  instrs := instrs0 ++ instrs1
  relocs := [⟨0x5, .pc32, "__malloc_context", (-4)⟩, ⟨0x185, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x230, .pc32, "debruijn32.0@4138c0", (-4)⟩, ⟨0x25a, .pc32, "med_cnt_tab", (-4)⟩,
    ⟨0x2e3, .pc32, "__malloc_context", 908⟩, ⟨0x376, .pc32, "__malloc_context", 908⟩,
    ⟨0x42c, .plt32, "__mmap", (-4)⟩, ⟨0x469, .pc32, "__malloc_context", 7⟩,
    ⟨0x534, .pc32, "__malloc_context", 844⟩, ⟨0x629, .pc32, "__malloc_context", 12⟩,
    ⟨0x642, .pc32, "__malloc_context", 12⟩, ⟨0x686, .pc32, "debruijn32.0@4138c0", (-4)⟩,
    ⟨0x6c9, .plt32, "alloc_slot", (-4)⟩, ⟨0x6d9, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x734, .pc32, "__malloc_context", 12⟩, ⟨0x769, .pc32, "__malloc_context", 12⟩,
    ⟨0x803, .pc32, "__malloc_context", 8⟩, ⟨0x8d4, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x8e3, .plt32, "__malloc_alloc_meta", (-4)⟩, ⟨0x91b, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x92c, .pc32, "small_cnt_tab", (-4)⟩]
  links := []
  offsets := (.node 0x0 offsets0 offsets1)
  firsts := (.node 0x0 (.node 0xf (.node 0x16 (.node 0x2a (.node 0x43 (.node 0x89 (.node 0x102
    (.node 0x242 .nil .nil) .nil) (.node 0x188 .nil .nil)) (.node 0xc9 (.node 0x15e .nil .nil)
    (.node 0x1eb .nil .nil))) (.node 0x5e (.node 0xac (.node 0x13f (.node 0x267 .nil .nil) .nil)
    (.node 0x1c3 .nil .nil)) (.node 0xe4 (.node 0x172 .nil .nil) (.node 0x212 .nil .nil))))
    (.node 0x30 (.node 0x53 (.node 0xa4 (.node 0x114 (.node 0x24e .nil .nil) .nil)
    (.node 0x19c .nil .nil)) (.node 0xd6 (.node 0x167 .nil .nil) (.node 0x1fd .nil .nil)))
    (.node 0x71 (.node 0xb9 (.node 0x14f .nil .nil) (.node 0x1d9 .nil .nil)) (.node 0xf0
    (.node 0x17c .nil .nil) (.node 0x229 .nil .nil))))) (.node 0x1e (.node 0x2c (.node 0x4b
    (.node 0x97 (.node 0x108 (.node 0x247 .nil .nil) .nil) (.node 0x193 .nil .nil)) (.node 0xcf
    (.node 0x163 .nil .nil) (.node 0x1fa .nil .nil))) (.node 0x64 (.node 0xb1
    (.node 0x14c .nil .nil) (.node 0x1ce .nil .nil)) (.node 0xeb (.node 0x176 .nil .nil)
    (.node 0x216 .nil .nil)))) (.node 0x3e (.node 0x59 (.node 0xa7 (.node 0x126
    (.node 0x25a .nil .nil) .nil) (.node 0x1ba .nil .nil)) (.node 0xde (.node 0x16c .nil .nil)
    (.node 0x20c .nil .nil))) (.node 0x82 (.node 0xbf (.node 0x159 .nil .nil)
    (.node 0x1e1 .nil .nil)) (.node 0xf9 (.node 0x185 .nil .nil) (.node 0x232 .nil .nil))))))
    (.node 0x12 (.node 0x17 (.node 0x2b (.node 0x48 (.node 0x90 (.node 0x106
    (.node 0x245 .nil .nil) .nil) (.node 0x18c .nil .nil)) (.node 0xcc (.node 0x161 .nil .nil)
    (.node 0x1f7 .nil .nil))) (.node 0x60 (.node 0xad (.node 0x14b (.node 0x26c .nil .nil) .nil)
    (.node 0x1cc .nil .nil)) (.node 0xe6 (.node 0x174 .nil .nil) (.node 0x214 .nil .nil))))
    (.node 0x37 (.node 0x58 (.node 0xa5 (.node 0x11d (.node 0x252 .nil .nil) .nil)
    (.node 0x1ab .nil .nil)) (.node 0xdc (.node 0x168 .nil .nil) (.node 0x200 .nil .nil)))
    (.node 0x76 (.node 0xbb (.node 0x153 .nil .nil) (.node 0x1df .nil .nil)) (.node 0xf7
    (.node 0x183 .nil .nil) (.node 0x22f .nil .nil))))) (.node 0x27 (.node 0x2f (.node 0x4d
    (.node 0x9f (.node 0x110 (.node 0x24a .nil .nil) .nil) (.node 0x197 .nil .nil)) (.node 0xd2
    (.node 0x165 .nil .nil) (.node 0x1fc .nil .nil))) (.node 0x6f (.node 0xb4
    (.node 0x14e .nil .nil) (.node 0x1d2 .nil .nil)) (.node 0xed (.node 0x17a .nil .nil)
    (.node 0x21c .nil .nil)))) (.node 0x42 (.node 0x5c (.node 0xab (.node 0x133
    (.node 0x25f .nil .nil) .nil) (.node 0x1bd .nil .nil)) (.node 0xe1 (.node 0x16e .nil .nil)
    (.node 0x211 .nil .nil))) (.node 0x88 (.node 0xc4 (.node 0x15b .nil .nil)
    (.node 0x1e5 .nil .nil)) (.node 0x100 (.node 0x186 .nil .nil) (.node 0x23d .nil .nil)))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [1] (.node [1]
    (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 1, 2, 1] (.node [2, 2, 2, 1]
    (.node [1, 2, 2] .nil .nil) .nil) (.node [2, 2, 2, 0] .nil .nil)) (.node [2, 3, 1]
    (.node [1, 2, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil)))
    (.node [2, 1] (.node [2] (.node [2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 1]
    (.node [2, 2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1, 2, 2, 1] .nil .nil))
    (.node [4, 1] (.node [2, 1] .nil .nil) (.node [2, 0] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 2, 2] (.node [2, 1, 2, 2, 1] (.node [2]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 1, 2, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] .nil .nil)) (.node [2, 2, 2, 2, 1, 0]
    (.node [0] .nil .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 2, 2, 4, 1] (.node [2, 2]
    (.node [2, 2, 2, 1] .nil .nil) (.node [1, 2, 1, 1, 2, 1] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 0] .nil .nil)
    (.node [2, 2, 2, 1, 4, 1] .nil .nil))))) (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1]
    (.node [2, 1] (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [2, 2, 2, 2, 2, 2, 1, 3]
    (.node [2, 2, 0] .nil .nil) .nil) (.node [2, 1, 1, 0] .nil .nil)) (.node [2, 2, 0]
    (.node [2, 0] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0]
    (.node [2, 2, 1] (.node [2, 1] .nil .nil) (.node [2, 2, 2, 0] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 2, 1] .nil .nil) (.node [1, 2, 2, 1, 2, 1] .nil .nil)))) (.node [2, 3, 1, 1]
    (.node [2, 1, 0] (.node [2, 2, 2, 1] (.node [2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2]
    (.node [4, 2, 2, 2, 1] .nil .nil) .nil) (.node [1, 1, 3] .nil .nil)) (.node [2, 2, 1]
    (.node [3, 1] .nil .nil) (.node [2, 2, 2, 2, 1] .nil .nil))) (.node [2, 2, 2, 2, 3, 1]
    (.node [2, 2, 2, 2, 1] (.node [2, 0] .nil .nil) (.node [2, 1, 1, 0] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [0] .nil .nil)
    (.node [2, 2, 2, 1, 1, 2, 2, 2, 1, 2, 0] .nil .nil)))))) (.node [2, 2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [2] (.node [2, 1, 0] (.node [2, 2, 2, 2, 2, 2, 2]
    (.node [2, 2] (.node [3, 1] .nil .nil) .nil) (.node [2, 1, 1, 1, 2, 2, 1] .nil .nil))
    (.node [2, 2, 0] (.node [2, 1] .nil .nil) (.node [2, 2, 2] .nil .nil))) (.node [2, 1, 2, 0]
    (.node [2, 2, 3, 1] (.node [0] (.node [2, 0] .nil .nil) .nil) (.node [3, 1] .nil .nil))
    (.node [2, 2, 2, 2, 1] (.node [2, 1] .nil .nil) (.node [2, 1] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [0] (.node [2, 1] (.node [1, 2, 3, 2, 2, 2, 2, 2, 2]
    (.node [2, 2, 2, 2, 2, 1, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] .nil .nil)) (.node [2, 2]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil)))
    (.node [2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 1, 0] (.node [2, 2, 3, 1]
    (.node [1, 2, 1, 1, 2, 1] .nil .nil) (.node [2, 0] .nil .nil)) (.node [2, 1]
    (.node [3, 1] .nil .nil) (.node [2, 2, 2] .nil .nil))))) (.node [2, 2, 1] (.node [0]
    (.node [2, 1, 2, 1, 2, 1] (.node [2, 2, 2, 2, 0] (.node [2, 2, 2, 1]
    (.node [2, 1, 1, 0] .nil .nil) .nil) (.node [2, 2, 2, 3, 1] .nil .nil)) (.node [2, 2, 4, 1]
    (.node [2, 1] .nil .nil) (.node [0] .nil .nil))) (.node [2, 2] (.node [2, 2, 2, 3, 1]
    (.node [0] .nil .nil) (.node [2, 1, 1, 1, 2, 2, 1] .nil .nil)) (.node [4, 2, 2]
    (.node [3, 1] .nil .nil) (.node [2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 3, 1] .nil .nil))))
    (.node [0] (.node [1, 0] (.node [0] (.node [2, 1, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2]
    (.node [2, 2, 2, 2, 2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1] .nil .nil))
    (.node [1, 2, 1] (.node [2, 2, 2, 0] .nil .nil) (.node [0] .nil .nil))) (.node [2]
    (.node [2, 3, 2, 2, 0] (.node [2, 2, 0] .nil .nil) (.node [2, 2, 2, 2, 2, 2] .nil .nil))
    (.node [3, 1] (.node [3, 1] .nil .nil) (.node [1, 2, 1, 2, 0] .nil .nil)))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0dffe (.node 0x6dff81ffc0d8fa (.node 0x6dff81ffc0dcb8
    (.node 0x6dff81ffc0dffd (.node 0x6dff81ffc0dffd (.node 0x6dff81ffc0fc3b
    (.node 0x6dff81ffc0fe7f .nil .nil) .nil) (.node 0x6dff81ffc0f8f2 .nil .nil))
    (.node 0x6dff81ffc0fdba (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0f0ff .nil .nil))) (.node 0x6dff81ffc0d8fa (.node 0x6dff81ffc0fdba
    (.node 0x6dff81ffc0cfff (.node 0x6dff81ffc0fdb3 .nil .nil) .nil)
    (.node 0x6dff81ffc0f1be .nil .nil)) (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0f7fe .nil .nil)))) (.node 0x6dff81ffc0d8f8 (.node 0x6dff81ffc0debf
    (.node 0x6dff81ffc0fdba (.node 0x6dff81ffc0fe78 (.node 0x6dff81ffc0deff .nil .nil) .nil)
    (.node 0x6dff81ffc0fdfc .nil .nil)) (.node 0x6dff81ffc0fbbf (.node 0x6dff81ffc0f9fa .nil .nil)
    (.node 0x6dff81ffc0f7ff .nil .nil))) (.node 0x6dff81ffc0dffc (.node 0x6dff81ffc0feba
    (.node 0x6dff81ffc0cff6 .nil .nil) (.node 0x6dff81ffc00ff7 .nil .nil)) (.node 0x6dff81ffc0f9fe
    (.node 0x6dff81ffc0f8b2 .nil .nil) (.node 0x6dff81ffc0fe7e .nil .nil)))))
    (.node 0x6dff81ffc0d8fc (.node 0x6dff81ffc0d8f8 (.node 0x6dff81ffc0deff
    (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc0fc39 (.node 0x6dff81ffc0de7c .nil .nil) .nil)
    (.node 0x6dff81fbc00ff6 .nil .nil)) (.node 0x6dff81ffc0fcba (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0f7ff .nil .nil))) (.node 0x6dff81ffc0dfb8 (.node 0x6dff81ffc0fdba
    (.node 0x6dff81ffc0cff6 .nil .nil) (.node 0x6dff81ffc0f0fe .nil .nil)) (.node 0x6dff81ffc0fffa
    (.node 0x6dff81ffc0fbfa .nil .nil) (.node 0x6dff81ffc0f6ff .nil .nil))))
    (.node 0x6dff81ffc0dffc (.node 0x6dff81ffc0debe (.node 0x6dff81ffc0fdba
    (.node 0x6dff81ffc0dffc (.node 0x6dff81ffc0fc30 .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fbfa .nil .nil)
    (.node 0x6dff81ffc0f6ff .nil .nil))) (.node 0x6dff81ffc0dff9 (.node 0x6dff81ffc0f7bf
    (.node 0x6dff81ffc00fd6 .nil .nil) (.node 0x6dff81f7c00ff6 .nil .nil)) (.node 0x6dff81ffc0fcba
    (.node 0x6dff81ffc0f9fa .nil .nil) (.node 0x6dff81ffc0fefd .nil .nil))))))
    (.node 0x6dff81ffc0debe (.node 0x6dff81ffc0d8f8 (.node 0x6dff81ffc0dcb8
    (.node 0x6dff81ffc0dfff (.node 0x6dff81ffc00fd2 (.node 0x6dff81ffc0f831
    (.node 0x6dff81ffc0fe7f .nil .nil) .nil) (.node 0x6dff81ffc00ff6 .nil .nil))
    (.node 0x6dff81ffc0fdb2 (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0f7fe .nil .nil))) (.node 0x6dff81ffc0d8f8 (.node 0x6dff81ffc0fdba
    (.node 0x0 (.node 0x6dff81ffc0fdb3 .nil .nil) .nil) (.node 0x6dff81ffc0f1fe .nil .nil))
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0f6ff .nil .nil)))) (.node 0x6dff81ffc0dff8 (.node 0x6dff81ffc0deff
    (.node 0x6dff81ffc0fdba (.node 0x6dff81ffc0df79 (.node 0x6dff81fec0ffd7 .nil .nil) .nil)
    (.node 0x6dff81ffc0fd7f .nil .nil)) (.node 0x6dff81ffc0fbbe (.node 0x6dff81ffc0fbfa .nil .nil)
    (.node 0x6dff81ffc0f7ff .nil .nil))) (.node 0x6dff81ffc0ddf8 (.node 0x6dff81ffc0ffba
    (.node 0x6dff81ffc00ff7 .nil .nil) (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81ffc0fdbb
    (.node 0x6dff81ffc0fbfa .nil .nil) (.node 0x6dff81ffc0fe7e .nil .nil)))))
    (.node 0x6dff81ffc0dbf8 (.node 0x0 (.node 0x6dff81ffc0defe (.node 0x6dff81ffc0fdb2
    (.node 0x6dff81ffc0fbbf (.node 0x6dff81fdc0cff6 .nil .nil) .nil)
    (.node 0x6dff81ffc0ff3f .nil .nil)) (.node 0x6dff81ffc0fbff (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x0 .nil .nil))) (.node 0x6dff81ffc0dffa (.node 0x6dff81ffc0fdbe (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc00ff6 .nil .nil)) (.node 0x6dff81ffc0f9fa (.node 0x6dff81ffc0fbfa .nil .nil)
    (.node 0x6dff81ffc0f6fe .nil .nil)))) (.node 0x0 (.node 0x6dff81ffc0debf
    (.node 0x6dff81ffc0fdba (.node 0x6dff81ffc0dffd (.node 0x6dff81ffc0fdb2 .nil .nil) .nil)
    (.node 0x6dff81ffc0fe79 .nil .nil)) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0f8f2 .nil .nil)
    (.node 0x0 .nil .nil))) (.node 0x6dff81ffc0dff9 (.node 0x6dff81ffc0ffbe
    (.node 0x6dff81ffc0fffa .nil .nil) (.node 0x6dff81ffc0f1fe .nil .nil)) (.node 0x6dff81ffc0fc3b
    (.node 0x6dff81ffc0fbfa .nil .nil) (.node 0x6dff81ffc0fe7e .nil .nil)))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b136 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 620) (movzxR32M8Effect (π.pc code 620) 4 3 (.base 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 620) (ForAllInputs (DataLoadPre (π.pc code 620) (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s ((π.pc code 620) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 620) 4 3 (.base 0 (.d8 0x2))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b135 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 615) (movzxR32M8Effect (π.pc code 615) 4 3 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 615) (ForAllInputs (DataLoadPre (π.pc code 615) (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s ((π.pc code 615) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 615) 4 3 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 616) (leaR32Effect (π.pc code 616) 7 2 (.abs (some 3) 2 0x0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 616) (fun s => s.RIP = (π.pc code 616)) (leaR32Effect (π.pc code 616) 7 2 (.abs (some 3) 2 0x0)) (Reg.operands [.gpr 3] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 617) (movsxdR64R32Effect (π.pc code 617) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 617) (fun s => s.RIP = (π.pc code 617)) (movsxdR64R32Effect (π.pc code 617) 3 2 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 618) (cmpR64R64Effect (π.pc code 618) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[1, 59]
    (.letOp (n := 62) (.exec (π.pc code 618) (fun s => s.RIP = (π.pc code 618)) (cmpR64R64Effect (π.pc code 618) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 59]
    (.letOp (n := 63) (.pure (condOp 3)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 136, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b134 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 607) (leaR64Effect (π.pc code 607) 2 (.sib 14 (some 14) 1 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 14] []) (.reg (.gpr 2))) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 607) (fun s => s.RIP = (π.pc code 607)) (leaR64Effect (π.pc code 607) 2 (.sib 14 (some 14) 1 .none)) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.out (π.pc code 608) (leaR64Effect (π.pc code 608) 0 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 608) (fun s => s.RIP = (π.pc code 608)) (leaR64Effect (π.pc code 608) 0 (.rip (π.rel32 code 20))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 609) (addR64R64Effect (π.pc code 609) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 609) (fun s => s.RIP = (π.pc code 609)) (addR64R64Effect (π.pc code 609) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 610) (movzxR32M8Effect (π.pc code 610) 3 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 610) (ForAllInputs (DataLoadPre (π.pc code 610) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 610) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 610) 3 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 611) (leaR32Effect (π.pc code 611) 7 2 (.abs (some 3) 2 0x0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 611) (fun s => s.RIP = (π.pc code 611)) (leaR32Effect (π.pc code 611) 7 2 (.abs (some 3) 2 0x0)) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 612) (movsxdR64R32Effect (π.pc code 612) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 612) (fun s => s.RIP = (π.pc code 612)) (movsxdR64R32Effect (π.pc code 612) 3 2 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 613) (cmpR64R64Effect (π.pc code 613) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[1, 65]
    (.letOp (n := 68) (.exec (π.pc code 613) (fun s => s.RIP = (π.pc code 613)) (cmpR64R64Effect (π.pc code 613) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 65]
    (.letOp (n := 69) (.pure (condOp 3)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 41, RegMap.args [(0, 59), (1, 1), (2, 65), (3, 61), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 135, RegMap.args [(0, 59), (1, 1), (2, 65), (3, 61), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b133 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 602) (cmpR32Imm8Effect (π.pc code 602) 4 12 0x8) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 602) (cmpR32Imm8Effect (π.pc code 602) 4 12 0x8) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 57) (.out (π.pc code 602) (cmpR32Imm8Effect (π.pc code 602) 4 12 0x8) (EffectPart.reads (.flag .OF) [.gpr 12] []) (.flag .OF)) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 602) (fun s => s.RIP = (π.pc code 602)) (cmpR32Imm8Effect (π.pc code 602) 4 12 0x8) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 603) (movR64M64Effect (π.pc code 603) 1 (.sib 15 (some 14) 3 (.d32 0x1d0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 15, .gpr 14] []) (.reg (.gpr 1))) #v[15, 14]
    (.letOp (n := 60) (.exec (π.pc code 603) (ForAllInputs (DataLoadPre (π.pc code 603) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d32 0x1d0)) s ((π.pc code 603) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 603) 1 (.sib 15 (some 14) 3 (.d32 0x1d0))) (Reg.operands [.gpr 15, .gpr 14] [])) #v[15, 14]
    (.letOp (n := 61) (.out (π.pc code 604) (movR64M64Effect (π.pc code 604) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 604) (ForAllInputs (DataLoadPre (π.pc code 604) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 604) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 604) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 605) (leaR64Effect (π.pc code 605) 8 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 605) (fun s => s.RIP = (π.pc code 605)) (leaR64Effect (π.pc code 605) 8 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 65) ⟨.local 34, RegMap.args [(1, 59), (4, 4), (5, 5), (7, 61), (8, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 134, RegMap.args [(1, 59), (4, 4), (5, 5), (7, 61), (8, 63), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b132 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 594) (movqXmmR64Effect (π.pc code 594) 5 1 0) (EffectPart.reads (.reg (.xmm 1)) [.gpr 0] []) (.reg (.xmm 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 594) (fun s => s.RIP = (π.pc code 594)) (movqXmmR64Effect (π.pc code 594) 5 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 595) (shlR32Effect (π.pc code 595) 4 13 4) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 595) (fun s => s.RIP = (π.pc code 595)) (shlR32Effect (π.pc code 595) 4 13 4) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 596) (movR64R64Effect (π.pc code 596) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 596) (fun s => s.RIP = (π.pc code 596)) (movR64R64Effect (π.pc code 596) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 597) (punpcklqdqXmmXmmEffect (π.pc code 597) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 597) (fun s => s.RIP = (π.pc code 597)) (punpcklqdqXmmXmmEffect (π.pc code 597) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[55, 55]
    (.letOp (n := 63) (.out (π.pc code 598) (movsxdR64R32Effect (π.pc code 598) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 598) (fun s => s.RIP = (π.pc code 598)) (movsxdR64R32Effect (π.pc code 598) 3 13 13) (Reg.operands [.gpr 13] [])) #v[57]
    (.letOp (n := 65) (.exec (π.pc code 599) (ForAllInputs (DataAlignedStorePre (π.pc code 599) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 599) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 599) 4 1 (.sib 4 none 0 .none)) (Reg.operands [.xmm 1, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 66) (.out (π.pc code 600) (testR64R64Effect (π.pc code 600) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 67) (.exec (π.pc code 600) (fun s => s.RIP = (π.pc code 600)) (testR64R64Effect (π.pc code 600) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 68) (.pure (condOp 4)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 133, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b131 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 590) (leaR64Effect (π.pc code 590) 8 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 590) (fun s => s.RIP = (π.pc code 590)) (leaR64Effect (π.pc code 590) 8 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 591) (ForAllInputs (DataStorePre (π.pc code 591) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 591) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 591) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 58) (.out (π.pc code 592) (movzxR32M16Effect (π.pc code 592) 5 13 (.sib 8 (some 14) 1 .none)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 8, .gpr 14] []) (.reg (.gpr 13))) #v[55, 14]
    (.letOp (n := 59) (.exec (π.pc code 592) (ForAllInputs (DataLoadPre (π.pc code 592) (fun s => AddrMode.addr (.sib 8 (some 14) 1 .none) s ((π.pc code 592) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 592) 5 13 (.sib 8 (some 14) 1 .none)) (Reg.operands [.gpr 8, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 60) (.out (π.pc code 593) (callEffect (fun _ => (π.sym "__malloc_alloc_meta")) (π.pc code 594)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 593) (ForAllInputs (DataPushPre (π.pc code 593))) (callEffect (fun _ => (π.sym "__malloc_alloc_meta")) (π.pc code 594)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 594⟩) #v[]
    (.terminate (.call ⟨.fn "__malloc_alloc_meta", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 132, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b130 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 586) (movdqaXmmM128Effect (π.pc code 586) 5 2 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 2)) [.gpr 4] []) (.reg (.xmm 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 586) (ForAllInputs (DataAlignedLoadPre (π.pc code 586) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 586) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 586) 5 2 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 587) (ForAllInputs (DataStorePre (π.pc code 587) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 587) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 587) 4 2 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 2, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 588) (ForAllInputs (DataStorePre (π.pc code 588) (fun s => AddrMode.addr (.sib 15 (some 14) 3 .none) s ((π.pc code 588) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 588) 5 (.sib 15 (some 14) 3 .none)) (Reg.operands [.gpr 5, .gpr 15, .gpr 14] [])) #v[5, 15, 14]
    (.terminate (.br ⟨.local 77, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b129 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 583) (leaR32Effect (π.pc code 583) 3 7 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 583) (fun s => s.RIP = (π.pc code 583)) (leaR32Effect (π.pc code 583) 3 7 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 584) (movR32R32Effect (π.pc code 584) 3 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 584) (fun s => s.RIP = (π.pc code 584)) (movR32R32Effect (π.pc code 584) 3 8 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.terminate (.br ⟨.local 69, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b128 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 581) (cmpR32R32Effect (π.pc code 581) 2 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 0]
    (.letOp (n := 56) (.out (π.pc code 581) (cmpR32R32Effect (π.pc code 581) 2 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 0]
    (.letOp (n := 57) (.exec (π.pc code 581) (fun s => s.RIP = (π.pc code 581)) (cmpR32R32Effect (π.pc code 581) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 127, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 129, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b127 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 578) (ForAllInputs (DataStorePre (π.pc code 578) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 578) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 578) (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 56) (.out (π.pc code 579) (addR32Imm8Effect (π.pc code 579) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 579) (fun s => s.RIP = (π.pc code 579)) (addR32Imm8Effect (π.pc code 579) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 580) (addR64R64Effect (π.pc code 580) 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 13] []) (.reg (.gpr 1))) #v[1, 13]
    (.letOp (n := 59) (.exec (π.pc code 580) (fun s => s.RIP = (π.pc code 580)) (addR64R64Effect (π.pc code 580) 1 13) (Reg.operands [.gpr 1, .gpr 13] [])) #v[1, 13]
    (.terminate (.br ⟨.local 128, RegMap.args [(0, 56), (1, 58), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b126 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 573) (ForAllInputs (DataStorePre (π.pc code 573) (fun s => AddrMode.addr (.base 10 (.d8 0xfc)) s ((π.pc code 573) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 573) 1 (.base 10 (.d8 0xfc))) (Reg.operands [.gpr 1, .gpr 10] [])) #v[1, 10]
    (.letOp (n := 56) (.out (π.pc code 574) (movR32Imm32Effect (π.pc code 574) 5 7 0xffffffa0) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 574) (fun s => s.RIP = (π.pc code 574)) (movR32Imm32Effect (π.pc code 574) 5 7 0xffffffa0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 575) (ForAllInputs (DataStorePre (π.pc code 575) (fun s => AddrMode.addr (.base 10 (.d8 0xfb)) s ((π.pc code 575) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 575) (.base 10 (.d8 0xfb)) 0x0) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.out (π.pc code 576) (movzxR32M8Effect (π.pc code 576) 4 0 (.base 6 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 576) (ForAllInputs (DataLoadPre (π.pc code 576) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 576) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 576) 4 0 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 125, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 562) (andR32Imm8Effect (π.pc code 562) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 562) (fun s => s.RIP = (π.pc code 562)) (andR32Imm8Effect (π.pc code 562) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 563) (leaR64Effect (π.pc code 563) 1 (.base 6 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 563) (fun s => s.RIP = (π.pc code 563)) (leaR64Effect (π.pc code 563) 1 (.base 6 (.d8 0xc))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 564) (addR32R32Effect (π.pc code 564) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 564) (fun s => s.RIP = (π.pc code 564)) (addR32R32Effect (π.pc code 564) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.exec (π.pc code 565) (ForAllInputs (DataStorePre (π.pc code 565) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 565) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 565) 3 0 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 0, .gpr 6] [])) #v[59, 6]
    (.letOp (n := 62) (.exec (π.pc code 566) (ForAllInputs (DataRmwPre (π.pc code 566) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 566) + BitVec.ofNat 64 8)) 8)) (andMImm32Effect (π.pc code 566) 8 64 (.base 5 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 63) (.out (π.pc code 567) (movzxR32M8Effect (π.pc code 567) 4 0 (.base 6 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 567) (ForAllInputs (DataLoadPre (π.pc code 567) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 567) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 567) 4 0 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 568) (andR32Imm8Effect (π.pc code 568) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 568) (fun s => s.RIP = (π.pc code 568)) (andR32Imm8Effect (π.pc code 568) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 569) (orR32Imm8Effect (π.pc code 569) 3 0 0xc0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 569) (fun s => s.RIP = (π.pc code 569)) (orR32Imm8Effect (π.pc code 569) 3 0 0xc0) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 570) (ForAllInputs (DataStorePre (π.pc code 570) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 570) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 570) 3 0 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 0, .gpr 6] [])) #v[67, 6]
    (.letOp (n := 70) (.out (π.pc code 571) (xorR32R32Effect (π.pc code 571) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 571) (fun s => s.RIP = (π.pc code 571)) (xorR32R32Effect (π.pc code 571) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 128, RegMap.args [(0, 70), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 559) (movR32R32Effect (π.pc code 559) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 559) (fun s => s.RIP = (π.pc code 559)) (movR32R32Effect (π.pc code 559) 2 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 560) (movzxR32M8Effect (π.pc code 560) 4 0 (.base 6 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 560) (ForAllInputs (DataLoadPre (π.pc code 560) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 560) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 560) 4 0 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 561) (shlR32Effect (π.pc code 561) 3 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 561) (fun s => s.RIP = (π.pc code 561)) (shlR32Effect (π.pc code 561) 3 7 5) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 125, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 553) (movR32R32Effect (π.pc code 553) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 553) (fun s => s.RIP = (π.pc code 553)) (movR32R32Effect (π.pc code 553) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 554) (negR32Effect (π.pc code 554) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 554) (fun s => s.RIP = (π.pc code 554)) (negR32Effect (π.pc code 554) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 555) (cdqeEffect (π.pc code 555) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 555) (fun s => s.RIP = (π.pc code 555)) (cdqeEffect (π.pc code 555) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 556) (ForAllInputs (DataStorePre (π.pc code 556) (fun s => AddrMode.addr (.sib 10 (some 0) 0 .none) s ((π.pc code 556) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 556) (.sib 10 (some 0) 0 .none) 0x0) (Reg.operands [.gpr 10, .gpr 0] [])) #v[10, 59]
    (.letOp (n := 62) (.out (π.pc code 557) (cmpR32Imm8Effect (π.pc code 557) 3 1 0x4) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 63) (.out (π.pc code 557) (cmpR32Imm8Effect (π.pc code 557) 3 1 0x4) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 64) (.out (π.pc code 557) (cmpR32Imm8Effect (π.pc code 557) 3 1 0x4) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 65) (.exec (π.pc code 557) (fun s => s.RIP = (π.pc code 557)) (cmpR32Imm8Effect (π.pc code 557) 3 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 66) (.pure (condOp 15)) #v[62, 63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 126, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 124, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 540) (movR64R64Effect (π.pc code 540) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 540) (fun s => s.RIP = (π.pc code 540)) (movR64R64Effect (π.pc code 540) 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 541) (subR64M64Effect (π.pc code 541) 0 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 541) (ForAllInputs (DataLoadPre (π.pc code 541) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 541) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 541) 0 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.out (π.pc code 542) (movR32M32Effect (π.pc code 542) 11 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 542) (ForAllInputs (DataLoadPre (π.pc code 542) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 542) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 542) 11 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 543) (ForAllInputs (DataStorePre (π.pc code 543) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 543) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 543) 3 1 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 1, .gpr 6] [])) #v[1, 6]
    (.letOp (n := 62) (.out (π.pc code 544) (subR64Imm8Effect (π.pc code 544) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 544) (fun s => s.RIP = (π.pc code 544)) (subR64Imm8Effect (π.pc code 544) 0 0x10) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 64) (.out (π.pc code 545) (xorR32R32Effect (π.pc code 545) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 545) (fun s => s.RIP = (π.pc code 545)) (xorR32R32Effect (π.pc code 545) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.out (π.pc code 546) (shrR64Effect (π.pc code 546) 4 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 67) (.exec (π.pc code 546) (fun s => s.RIP = (π.pc code 546)) (shrR64Effect (π.pc code 546) 4 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[62]
    (.letOp (n := 68) (.exec (π.pc code 547) (ForAllInputs (DataStorePre (π.pc code 547) (fun s => AddrMode.addr (.base 6 (.d8 0xfe)) s ((π.pc code 547) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 547) 4 0 (.base 6 (.d8 0xfe))) (Reg.operands [.gpr 0, .gpr 6] [])) #v[66, 6]
    (.letOp (n := 69) (.out (π.pc code 548) (movR32R32Effect (π.pc code 548) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 70) (.exec (π.pc code 548) (fun s => s.RIP = (π.pc code 548)) (movR32R32Effect (π.pc code 548) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 71) (.out (π.pc code 549) (movR64R64Effect (π.pc code 549) 1 10) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10] []) (.reg (.gpr 1))) #v[10]
    (.letOp (n := 72) (.exec (π.pc code 549) (fun s => s.RIP = (π.pc code 549)) (movR64R64Effect (π.pc code 549) 1 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 73) (.out (π.pc code 550) (subR64R64Effect (π.pc code 550) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[71, 6]
    (.letOp (n := 74) (.exec (π.pc code 550) (fun s => s.RIP = (π.pc code 550)) (subR64R64Effect (π.pc code 550) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[71, 6]
    (.letOp (n := 75) (.out (π.pc code 551) (subR32R32Effect (π.pc code 551) 3 1 11) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 11] []) (.reg (.gpr 1))) #v[73, 59]
    (.letOp (n := 76) (.out (π.pc code 551) (subR32R32Effect (π.pc code 551) 3 1 11) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 11] []) (.flag .ZF)) #v[73, 59]
    (.letOp (n := 77) (.exec (π.pc code 551) (fun s => s.RIP = (π.pc code 551)) (subR32R32Effect (π.pc code 551) 3 1 11) (Reg.operands [.gpr 1, .gpr 11] [])) #v[73, 59]
    (.letOp (n := 78) (.pure (condOp 4)) #v[76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 125, RegMap.args [(0, 69), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 123, RegMap.args [(0, 69), (1, 75), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 534) (ForAllInputs (DataStorePre (π.pc code 534) (fun s => AddrMode.addr (.base 6 (.d8 0xfe)) s ((π.pc code 534) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 534) 4 0 (.base 6 (.d8 0xfe))) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 56) (.out (π.pc code 535) (shlR32Effect (π.pc code 535) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 535) (fun s => s.RIP = (π.pc code 535)) (shlR32Effect (π.pc code 535) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 536) (cdqeEffect (π.pc code 536) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 536) (fun s => s.RIP = (π.pc code 536)) (cdqeEffect (π.pc code 536) 2) (Reg.operands [.gpr 0] [])) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 537) (ForAllInputs (DataStorePre (π.pc code 537) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 537) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 537) (.base 6 (.d8 0xfd)) 0xe0) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 538) (addR64R64Effect (π.pc code 538) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 58]
    (.letOp (n := 62) (.exec (π.pc code 538) (fun s => s.RIP = (π.pc code 538)) (addR64R64Effect (π.pc code 538) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 58]
    (.letOp (n := 63) (.exec (π.pc code 539) (ForAllInputs (DataStorePre (π.pc code 539) (fun s => AddrMode.addr (.base 6 (.d8 0xfc)) s ((π.pc code 539) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 539) (.base 6 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 6] [])) #v[61]
    (.terminate (.br ⟨.local 122, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 532) (testR32R32Effect (π.pc code 532) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 532) (fun s => s.RIP = (π.pc code 532)) (testR32R32Effect (π.pc code 532) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 122, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 121, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 530) (movzxR32M8Effect (π.pc code 530) 7 0 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 530) (ForAllInputs (DataLoadPre (π.pc code 530) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 530) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 530) 7 0 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 113, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b118 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 118)) 55⟩ { target := .local 118, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 524) (subR32R32Effect (π.pc code 524) 3 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 9] []) (.reg (.gpr 0))) #v[0, 9]
    (.letOp (n := 56) (.exec (π.pc code 524) (fun s => s.RIP = (π.pc code 524)) (subR32R32Effect (π.pc code 524) 3 0 9) (Reg.operands [.gpr 0, .gpr 9] [])) #v[0, 9]
    (.letOp (n := 57) (.out (π.pc code 525) (subR32Imm8Effect (π.pc code 525) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 525) (fun s => s.RIP = (π.pc code 525)) (subR32Imm8Effect (π.pc code 525) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 526) (movsxdR64R32Effect (π.pc code 526) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 526) (fun s => s.RIP = (π.pc code 526)) (movsxdR64R32Effect (π.pc code 526) 3 8 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 527) (cmpR64R64Effect (π.pc code 527) 9 8) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 8] []) (.flag .CF)) #v[9, 59]
    (.letOp (n := 62) (.exec (π.pc code 527) (fun s => s.RIP = (π.pc code 527)) (cmpR64R64Effect (π.pc code 527) 9 8) (Reg.operands [.gpr 9, .gpr 8] [])) #v[9, 59]
    (.letOp (n := 63) (.pure (condOp 3)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 120, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 118, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 512) (shrR64Effect (π.pc code 512) 4 8 5) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 512) (fun s => s.RIP = (π.pc code 512)) (shrR64Effect (π.pc code 512) 4 8 5) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 513) (orR64R64Effect (π.pc code 513) 8 9) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 9] []) (.reg (.gpr 8))) #v[55, 9]
    (.letOp (n := 58) (.exec (π.pc code 513) (fun s => s.RIP = (π.pc code 513)) (orR64R64Effect (π.pc code 513) 8 9) (Reg.operands [.gpr 8, .gpr 9] [])) #v[55, 9]
    (.letOp (n := 59) (.out (π.pc code 514) (movR64R64Effect (π.pc code 514) 11 8) (EffectPart.reads (.reg (.gpr 11)) [.gpr 8] []) (.reg (.gpr 11))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 514) (fun s => s.RIP = (π.pc code 514)) (movR64R64Effect (π.pc code 514) 11 8) (Reg.operands [.gpr 8] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 515) (shrR64Effect (π.pc code 515) 4 11 2) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 11))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 515) (fun s => s.RIP = (π.pc code 515)) (shrR64Effect (π.pc code 515) 4 11 2) (Reg.operands [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 516) (orR64R64Effect (π.pc code 516) 8 11) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 11] []) (.reg (.gpr 8))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 516) (fun s => s.RIP = (π.pc code 516)) (orR64R64Effect (π.pc code 516) 8 11) (Reg.operands [.gpr 8, .gpr 11] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 517) (movR64R64Effect (π.pc code 517) 11 8) (EffectPart.reads (.reg (.gpr 11)) [.gpr 8] []) (.reg (.gpr 11))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 517) (fun s => s.RIP = (π.pc code 517)) (movR64R64Effect (π.pc code 517) 11 8) (Reg.operands [.gpr 8] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 518) (shrR64Effect (π.pc code 518) 4 11 4) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 11))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 518) (fun s => s.RIP = (π.pc code 518)) (shrR64Effect (π.pc code 518) 4 11 4) (Reg.operands [.gpr 11, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 519) (orR64R64Effect (π.pc code 519) 8 11) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 11] []) (.reg (.gpr 8))) #v[63, 67]
    (.letOp (n := 70) (.exec (π.pc code 519) (fun s => s.RIP = (π.pc code 519)) (orR64R64Effect (π.pc code 519) 8 11) (Reg.operands [.gpr 8, .gpr 11] [])) #v[63, 67]
    (.letOp (n := 71) (.out (π.pc code 520) (andR32R32Effect (π.pc code 520) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[0, 69]
    (.letOp (n := 72) (.exec (π.pc code 520) (fun s => s.RIP = (π.pc code 520)) (andR32R32Effect (π.pc code 520) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[0, 69]
    (.letOp (n := 73) (.out (π.pc code 521) (movsxdR64R32Effect (π.pc code 521) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 521) (fun s => s.RIP = (π.pc code 521)) (movsxdR64R32Effect (π.pc code 521) 3 8 0) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 522) (cmpR64R64Effect (π.pc code 522) 9 8) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 8] []) (.flag .CF)) #v[9, 73]
    (.letOp (n := 76) (.exec (π.pc code 522) (fun s => s.RIP = (π.pc code 522)) (cmpR64R64Effect (π.pc code 522) 9 8) (Reg.operands [.gpr 9, .gpr 8] [])) #v[9, 73]
    (.letOp (n := 77) (.pure (condOp 3)) #v[75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 120, RegMap.args [(0, 71), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 73), (9, 9), (10, 10), (11, 67), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 117, RegMap.args [(0, 71), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 73), (9, 9), (10, 10), (11, 67), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 509) (movsxdR64R32Effect (π.pc code 509) 3 11 0) (EffectPart.reads (.reg (.gpr 11)) [.gpr 0] []) (.reg (.gpr 11))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 509) (fun s => s.RIP = (π.pc code 509)) (movsxdR64R32Effect (π.pc code 509) 3 11 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 510) (cmpR64R64Effect (π.pc code 510) 9 11) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 11] []) (.flag .CF)) #v[9, 55]
    (.letOp (n := 58) (.exec (π.pc code 510) (fun s => s.RIP = (π.pc code 510)) (cmpR64R64Effect (π.pc code 510) 9 11) (Reg.operands [.gpr 9, .gpr 11] [])) #v[9, 55]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 116, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b114 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 114)) 55⟩ { target := .local 114, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 506) (cmpM8Imm8Effect (π.pc code 506) 4 (.base 6 (.d8 0xfc)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 506) (ForAllInputs (DataLoadPre (π.pc code 506) (fun s => AddrMode.addr (.base 6 (.d8 0xfc)) s ((π.pc code 506) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 506) 4 (.base 6 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 114, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 503) (movzxR32M16Effect (π.pc code 503) 4 0 (.base 6 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 503) (ForAllInputs (DataLoadPre (π.pc code 503) (fun s => AddrMode.addr (.base 6 (.d8 0xfe)) s ((π.pc code 503) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 503) 4 0 (.base 6 (.d8 0xfe))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 504) (addR32Imm8Effect (π.pc code 504) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 504) (fun s => s.RIP = (π.pc code 504)) (addR32Imm8Effect (π.pc code 504) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 505) (movzxR32R8Effect (π.pc code 505) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 505) (fun s => s.RIP = (π.pc code 505)) (movzxR32R8Effect (π.pc code 505) 3 0 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.terminate (.br ⟨.local 113, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 491) (movR64R64Effect (π.pc code 491) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 491) (fun s => s.RIP = (π.pc code 491)) (movR64R64Effect (π.pc code 491) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 492) (movR64M64Effect (π.pc code 492) 10 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 492) (ForAllInputs (DataLoadPre (π.pc code 492) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 492) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 492) 10 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 493) (subR64R64Effect (π.pc code 493) 8 6) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 6] []) (.reg (.gpr 8))) #v[55, 6]
    (.letOp (n := 60) (.exec (π.pc code 493) (fun s => s.RIP = (π.pc code 493)) (subR64R64Effect (π.pc code 493) 8 6) (Reg.operands [.gpr 8, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 61) (.out (π.pc code 494) (movsxdR64R32Effect (π.pc code 494) 3 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 494) (fun s => s.RIP = (π.pc code 494)) (movsxdR64R32Effect (π.pc code 494) 3 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 495) (imulR64R64Effect (π.pc code 495) 4 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[61, 0]
    (.letOp (n := 64) (.exec (π.pc code 495) (fun s => s.RIP = (π.pc code 495)) (imulR64R64Effect (π.pc code 495) 4 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[61, 0]
    (.letOp (n := 65) (.out (π.pc code 496) (subR64Imm8Effect (π.pc code 496) 8 0x4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 496) (fun s => s.RIP = (π.pc code 496)) (subR64Imm8Effect (π.pc code 496) 8 0x4) (Reg.operands [.gpr 8] [])) #v[59]
    (.letOp (n := 67) (.out (π.pc code 497) (movR64R64Effect (π.pc code 497) 9 8) (EffectPart.reads (.reg (.gpr 9)) [.gpr 8] []) (.reg (.gpr 9))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (movR64R64Effect (π.pc code 497) 9 8) (Reg.operands [.gpr 8] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 498) (shrR64Effect (π.pc code 498) 4 9 4) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 9))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 498) (fun s => s.RIP = (π.pc code 498)) (shrR64Effect (π.pc code 498) 4 9 4) (Reg.operands [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 499) (leaR64Effect (π.pc code 499) 6 (.sib 10 (some 6) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10, .gpr 6] []) (.reg (.gpr 6))) #v[57, 63]
    (.letOp (n := 72) (.exec (π.pc code 499) (fun s => s.RIP = (π.pc code 499)) (leaR64Effect (π.pc code 499) 6 (.sib 10 (some 6) 0 (.d8 0x10))) (Reg.operands [.gpr 10, .gpr 6] [])) #v[57, 63]
    (.letOp (n := 73) (.out (π.pc code 500) (cmpM8Imm8Effect (π.pc code 500) 4 (.base 6 (.d8 0xfd)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 500) (ForAllInputs (DataLoadPre (π.pc code 500) (fun s => AddrMode.addr (.base 6 (.d8 0xfd)) s ((π.pc code 500) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 500) 4 (.base 6 (.d8 0xfd)) 0x0) (Reg.operands [.gpr 6] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 501) (leaR64Effect (π.pc code 501) 10 (.sib 6 (some 0) 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 6, .gpr 0] []) (.reg (.gpr 10))) #v[71, 0]
    (.letOp (n := 76) (.exec (π.pc code 501) (fun s => s.RIP = (π.pc code 501)) (leaR64Effect (π.pc code 501) 10 (.sib 6 (some 0) 0 (.d8 0xfc))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[71, 0]
    (.letOp (n := 77) (.pure (condOp 4)) #v[73]
    (.terminate (.condBr (Fin.last 77) ⟨.local 119, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 65), (9, 69), (10, 75), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 112, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 71), (7, 7), (8, 65), (9, 69), (10, 75), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 485) (movzxR32M16Effect (π.pc code 485) 4 0 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 485) (ForAllInputs (DataLoadPre (π.pc code 485) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 485) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 485) 4 0 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 486) (shrR16Effect (π.pc code 486) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (shrR16Effect (π.pc code 486) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 487) (andR32Imm8Effect (π.pc code 487) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 487) (fun s => s.RIP = (π.pc code 487)) (andR32Imm8Effect (π.pc code 487) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 488) (movzxR32M16Effect (π.pc code 488) 5 0 (.sib 8 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0] []) (.reg (.gpr 0))) #v[8, 59]
    (.letOp (n := 62) (.exec (π.pc code 488) (ForAllInputs (DataLoadPre (π.pc code 488) (fun s => AddrMode.addr (.sib 8 (some 0) 1 .none) s ((π.pc code 488) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 488) 5 0 (.sib 8 (some 0) 1 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 59]
    (.letOp (n := 63) (.out (π.pc code 489) (shlR32Effect (π.pc code 489) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 489) (fun s => s.RIP = (π.pc code 489)) (shlR32Effect (π.pc code 489) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 490) (cdqeEffect (π.pc code 490) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 490) (fun s => s.RIP = (π.pc code 490)) (cdqeEffect (π.pc code 490) 2) (Reg.operands [.gpr 0] [])) #v[63]
    (.terminate (.br ⟨.local 111, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 481) (movdqaXmmM128Effect (π.pc code 481) 5 4 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 4)) [.gpr 4] []) (.reg (.xmm 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 481) (ForAllInputs (DataAlignedLoadPre (π.pc code 481) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 481) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 481) 5 4 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 482) (ForAllInputs (DataStorePre (π.pc code 482) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 482) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 482) 4 4 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 483) (ForAllInputs (DataStorePre (π.pc code 483) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 483) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 483) 5 (.rip (π.rel32 code 15))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 108, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 55), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 479) (movR32Imm32Effect (π.pc code 479) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 479) (fun s => s.RIP = (π.pc code 479)) (movR32Imm32Effect (π.pc code 479) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 473) (ForAllInputs (DataStorePre (π.pc code 473) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 473) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 473) 0 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.letOp (n := 56) (.out (π.pc code 474) (movR64M64Effect (π.pc code 474) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 474) (ForAllInputs (DataLoadPre (π.pc code 474) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 474) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 474) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 475) (ForAllInputs (DataStorePre (π.pc code 475) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 475) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 475) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[56, 5]
    (.letOp (n := 59) (.exec (π.pc code 476) (ForAllInputs (DataStorePre (π.pc code 476) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 476) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 476) 5 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 56]
    (.letOp (n := 60) (.out (π.pc code 477) (movR64M64Effect (π.pc code 477) 0 (.base 5 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 61) (.exec (π.pc code 477) (ForAllInputs (DataLoadPre (π.pc code 477) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 477) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 477) 0 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 478) (ForAllInputs (DataStorePre (π.pc code 478) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 478) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 478) 5 (.base 0 .none)) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 60]
    (.terminate (.br ⟨.local 108, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 466) (pxorXmmXmmEffect (π.pc code 466) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 466) (fun s => s.RIP = (π.pc code 466)) (pxorXmmXmmEffect (π.pc code 466) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 467) (ForAllInputs (DataStorePre (π.pc code 467) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 467) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 467) (.base 5 (.d8 0x20)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 468) (ForAllInputs (DataStorePre (π.pc code 468) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 468) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 468) 4 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.exec (π.pc code 469) (ForAllInputs (DataStorePre (π.pc code 469) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 469) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 469) 4 0 (.base 5 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 60) (.out (π.pc code 470) (movR64M64Effect (π.pc code 470) 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 470) (ForAllInputs (DataLoadPre (π.pc code 470) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 470) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 470) 0 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 471) (testR64R64Effect (π.pc code 471) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[60, 60]
    (.letOp (n := 63) (.exec (π.pc code 471) (fun s => s.RIP = (π.pc code 471)) (testR64R64Effect (π.pc code 471) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[60, 60]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 109, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 107, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 462) (movR64M64Effect (π.pc code 462) 0 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 462) (ForAllInputs (DataLoadPre (π.pc code 462) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 462) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 462) 0 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 463) (andRaxImm32Effect (π.pc code 463) 0xfffff000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 463) (fun s => s.RIP = (π.pc code 463)) (andRaxImm32Effect (π.pc code 463) 0xfffff000) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 464) (subR64Imm8Effect (π.pc code 464) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 464) (fun s => s.RIP = (π.pc code 464)) (subR64Imm8Effect (π.pc code 464) 0 0x10) (Reg.operands [.gpr 0] [])) #v[57]
    (.terminate (.br ⟨.local 111, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 460) (cmpMImm32Effect (π.pc code 460) 8 64 (.base 7 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 460) (cmpMImm32Effect (π.pc code 460) 8 64 (.base 7 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 460) (ForAllInputs (DataLoadPre (π.pc code 460) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 460) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 460) 8 64 (.base 7 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 110, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 105, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 451) (movsxdR64R32Effect (π.pc code 451) 3 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 451) (fun s => s.RIP = (π.pc code 451)) (movsxdR64R32Effect (π.pc code 451) 3 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 452) (movR64M64Effect (π.pc code 452) 7 (.sib 15 (some 0) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 452) (ForAllInputs (DataLoadPre (π.pc code 452) (fun s => AddrMode.addr (.sib 15 (some 0) 3 (.d8 0x50)) s ((π.pc code 452) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 452) 7 (.sib 15 (some 0) 3 (.d8 0x50))) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 453) (movzxR32M16Effect (π.pc code 453) 5 0 (.sib 8 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0] []) (.reg (.gpr 0))) #v[8, 55]
    (.letOp (n := 60) (.exec (π.pc code 453) (ForAllInputs (DataLoadPre (π.pc code 453) (fun s => AddrMode.addr (.sib 8 (some 0) 1 .none) s ((π.pc code 453) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 453) 5 0 (.sib 8 (some 0) 1 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 55]
    (.letOp (n := 61) (.out (π.pc code 454) (shlR32Effect (π.pc code 454) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 454) (fun s => s.RIP = (π.pc code 454)) (shlR32Effect (π.pc code 454) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 455) (subR32Imm8Effect (π.pc code 455) 3 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 455) (fun s => s.RIP = (π.pc code 455)) (subR32Imm8Effect (π.pc code 455) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 456) (ForAllInputs (DataStorePre (π.pc code 456) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 456) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 456) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 66) (.out (π.pc code 457) (movsxdR64R32Effect (π.pc code 457) 3 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 457) (fun s => s.RIP = (π.pc code 457)) (movsxdR64R32Effect (π.pc code 457) 3 6 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 458) (testM8Imm8Effect (π.pc code 458) 4 (.base 7 (.d8 0x20)) 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[57]
    (.letOp (n := 69) (.exec (π.pc code 458) (ForAllInputs (DataLoadPre (π.pc code 458) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 458) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 458) 4 (.base 7 (.d8 0x20)) 0x1f) (Reg.operands [.gpr 7] [])) #v[57]
    (.letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 110, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (7, 57), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 104, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 66), (7, 57), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 445) (movR32M32LowEffect (π.pc code 445) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 445) (ForAllInputs (DataLoadPre (π.pc code 445) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 445) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 445) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 446) (movR64M64Effect (π.pc code 446) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 446) (ForAllInputs (DataLoadPre (π.pc code 446) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 446) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 446) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 447) (leaR64Effect (π.pc code 447) 8 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 447) (fun s => s.RIP = (π.pc code 447)) (leaR64Effect (π.pc code 447) 8 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 448) (testR32R32Effect (π.pc code 448) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 62) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (testR32R32Effect (π.pc code 448) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 63) (.out (π.pc code 449) (movR32R32Effect (π.pc code 449) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (movR32R32Effect (π.pc code 449) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.pure (condOp 8)) #v[61]
    (.terminate (.condBr (Fin.last 65) ⟨.local 106, RegMap.args [(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 103, RegMap.args [(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 442) (ForAllInputs (DataStorePre (π.pc code 442) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 442) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 442) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 56) (.exec (π.pc code 443) (ForAllInputs (DataStorePre (π.pc code 443) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 443) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 443) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 57) (.out (π.pc code 444) (callEffect (fun _ => (π.sym "alloc_slot")) (π.pc code 445)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 444) (ForAllInputs (DataPushPre (π.pc code 444))) (callEffect (fun _ => (π.sym "alloc_slot")) (π.pc code 445)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 445⟩) #v[]
    (.terminate (.call ⟨.fn "alloc_slot", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 102, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 427) (leaR64Effect (π.pc code 427) 7 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 427) (fun s => s.RIP = (π.pc code 427)) (leaR64Effect (π.pc code 427) 7 (.rip (π.rel32 code 11))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 428) (imulR32R32Imm32Effect (π.pc code 428) 6 0 0 0x76be629) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 428) (fun s => s.RIP = (π.pc code 428)) (imulR32R32Imm32Effect (π.pc code 428) 6 0 0 0x76be629) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 429) (shrR32Effect (π.pc code 429) 3 0 27) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 429) (fun s => s.RIP = (π.pc code 429)) (shrR32Effect (π.pc code 429) 3 0 27) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 430) (movsxR32M8Effect (π.pc code 430) 4 0 (.sib 7 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7, .gpr 0] []) (.reg (.gpr 0))) #v[55, 59]
    (.letOp (n := 62) (.exec (π.pc code 430) (ForAllInputs (DataLoadPre (π.pc code 430) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((π.pc code 430) + BitVec.ofNat 64 4)) 1)) (movsxR32M8Effect (π.pc code 430) 4 0 (.sib 7 (some 0) 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[55, 59]
    (.letOp (n := 63) (.out (π.pc code 431) (leaR32Effect (π.pc code 431) 7 7 (.abs (some 0) 2 0xfffffffc)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 431) (fun s => s.RIP = (π.pc code 431)) (leaR32Effect (π.pc code 431) 7 7 (.abs (some 0) 2 0xfffffffc)) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 432) (leaR32Effect (π.pc code 432) 3 0 (.base 7 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (leaR32Effect (π.pc code 432) 3 0 (.base 7 (.d8 0x1))) (Reg.operands [.gpr 7] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 433) (cdqeEffect (π.pc code 433) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 433) (fun s => s.RIP = (π.pc code 433)) (cdqeEffect (π.pc code 433) 2) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 434) (movzxR32M16Effect (π.pc code 434) 5 9 (.sib 8 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 8, .gpr 0] []) (.reg (.gpr 9))) #v[8, 67]
    (.letOp (n := 70) (.exec (π.pc code 434) (ForAllInputs (DataLoadPre (π.pc code 434) (fun s => AddrMode.addr (.sib 8 (some 0) 1 .none) s ((π.pc code 434) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 434) 5 9 (.sib 8 (some 0) 1 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 67]
    (.letOp (n := 71) (.out (π.pc code 435) (leaR32Effect (π.pc code 435) 3 0 (.base 7 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 72) (.exec (π.pc code 435) (fun s => s.RIP = (π.pc code 435)) (leaR32Effect (π.pc code 435) 3 0 (.base 7 (.d8 0x2))) (Reg.operands [.gpr 7] [])) #v[63]
    (.letOp (n := 73) (.out (π.pc code 436) (cmpR64R64Effect (π.pc code 436) 9 1) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 1] []) (.flag .CF)) #v[69, 1]
    (.letOp (n := 74) (.exec (π.pc code 436) (fun s => s.RIP = (π.pc code 436)) (cmpR64R64Effect (π.pc code 436) 9 1) (Reg.operands [.gpr 9, .gpr 1] [])) #v[69, 1]
    (.letOp (n := 75) (.out (π.pc code 437) (atFlags (condHolds 2) (cmovR32R32Effect (π.pc code 437) 3 7 0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 7))) #v[63, 71, 73]
    (.letOp (n := 76) (.exec (π.pc code 437) (fun s => s.RIP = (π.pc code 437)) (atFlags (condHolds 2) (cmovR32R32Effect (π.pc code 437) 3 7 0)) (Reg.operands [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[63, 71, 73]
    (.letOp (n := 77) (.out (π.pc code 438) (movsxdR64R32Effect (π.pc code 438) 3 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 438) (fun s => s.RIP = (π.pc code 438)) (movsxdR64R32Effect (π.pc code 438) 3 0 7) (Reg.operands [.gpr 7] [])) #v[75]
    (.letOp (n := 79) (.out (π.pc code 439) (movzxR32M16Effect (π.pc code 439) 5 0 (.sib 8 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0] []) (.reg (.gpr 0))) #v[8, 77]
    (.letOp (n := 80) (.exec (π.pc code 439) (ForAllInputs (DataLoadPre (π.pc code 439) (fun s => AddrMode.addr (.sib 8 (some 0) 1 .none) s ((π.pc code 439) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 439) 5 0 (.sib 8 (some 0) 1 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 77]
    (.letOp (n := 81) (.out (π.pc code 440) (cmpR64R64Effect (π.pc code 440) 0 1) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 1] []) (.flag .CF)) #v[79, 1]
    (.letOp (n := 82) (.exec (π.pc code 440) (fun s => s.RIP = (π.pc code 440)) (cmpR64R64Effect (π.pc code 440) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[79, 1]
    (.letOp (n := 83) (.out (π.pc code 441) (atFlags StatusFlags.CF (adcR32Imm8Effect (π.pc code 441) 3 7 0x0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 7))) #v[75, 81]
    (.letOp (n := 84) (.exec (π.pc code 441) (fun s => s.RIP = (π.pc code 441)) (atFlags StatusFlags.CF (adcR32Imm8Effect (π.pc code 441) 3 7 0x0)) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[75, 81]
    (.terminate (.br ⟨.local 101, RegMap.args [(0, 79), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 83), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 412) (leaR64Effect (π.pc code 412) 1 (.base 7 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 412) (fun s => s.RIP = (π.pc code 412)) (leaR64Effect (π.pc code 412) 1 (.base 7 (.d8 0x1))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 413) (movR32R32Effect (π.pc code 413) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 413) (fun s => s.RIP = (π.pc code 413)) (movR32R32Effect (π.pc code 413) 2 7 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 414) (movR32R32Effect (π.pc code 414) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 414) (fun s => s.RIP = (π.pc code 414)) (movR32R32Effect (π.pc code 414) 2 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 415) (shrR32Effect (π.pc code 415) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 415) (fun s => s.RIP = (π.pc code 415)) (shrR32Effect (π.pc code 415) 2 7 1) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 416) (shrR32Effect (π.pc code 416) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 416) (fun s => s.RIP = (π.pc code 416)) (shrR32Effect (π.pc code 416) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 417) (orR32R32Effect (π.pc code 417) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[63, 61]
    (.letOp (n := 66) (.exec (π.pc code 417) (fun s => s.RIP = (π.pc code 417)) (orR32R32Effect (π.pc code 417) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[63, 61]
    (.letOp (n := 67) (.out (π.pc code 418) (movR32R32Effect (π.pc code 418) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 418) (fun s => s.RIP = (π.pc code 418)) (movR32R32Effect (π.pc code 418) 2 7 0) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 419) (shrR32Effect (π.pc code 419) 3 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 419) (fun s => s.RIP = (π.pc code 419)) (shrR32Effect (π.pc code 419) 3 7 2) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 420) (orR32R32Effect (π.pc code 420) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[65, 69]
    (.letOp (n := 72) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (orR32R32Effect (π.pc code 420) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[65, 69]
    (.letOp (n := 73) (.out (π.pc code 421) (movR32R32Effect (π.pc code 421) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 421) (fun s => s.RIP = (π.pc code 421)) (movR32R32Effect (π.pc code 421) 2 7 0) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 422) (shrR32Effect (π.pc code 422) 3 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 422) (fun s => s.RIP = (π.pc code 422)) (shrR32Effect (π.pc code 422) 3 7 4) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 423) (orR32R32Effect (π.pc code 423) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[71, 75]
    (.letOp (n := 78) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (orR32R32Effect (π.pc code 423) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[71, 75]
    (.letOp (n := 79) (.out (π.pc code 424) (leaR32Effect (π.pc code 424) 3 7 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[77]
    (.letOp (n := 80) (.exec (π.pc code 424) (fun s => s.RIP = (π.pc code 424)) (leaR32Effect (π.pc code 424) 3 7 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[77]
    (.letOp (n := 81) (.out (π.pc code 425) (notR32Effect (π.pc code 425) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[77]
    (.letOp (n := 82) (.exec (π.pc code 425) (fun s => s.RIP = (π.pc code 425)) (notR32Effect (π.pc code 425) 2 0) (Reg.operands [.gpr 0] [])) #v[77]
    (.letOp (n := 83) (.out (π.pc code 426) (andR32R32Effect (π.pc code 426) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[81, 79]
    (.letOp (n := 84) (.exec (π.pc code 426) (fun s => s.RIP = (π.pc code 426)) (andR32R32Effect (π.pc code 426) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[81, 79]
    (.terminate (.br ⟨.local 100, RegMap.args [(0, 83), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 79), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 407) (movR64R64Effect (π.pc code 407) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 407) (fun s => s.RIP = (π.pc code 407)) (movR64R64Effect (π.pc code 407) 7 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 408) (leaR64Effect (π.pc code 408) 6 (.base 9 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 408) (fun s => s.RIP = (π.pc code 408)) (leaR64Effect (π.pc code 408) 6 (.base 9 (.d8 0xc))) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 409) (shrR64Effect (π.pc code 409) 4 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 409) (fun s => s.RIP = (π.pc code 409)) (shrR64Effect (π.pc code 409) 4 7 4) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 410) (cmpR64Imm32Effect (π.pc code 410) 9 0x90) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 62) (.out (π.pc code 410) (cmpR64Imm32Effect (π.pc code 410) 9 0x90) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 63) (.exec (π.pc code 410) (fun s => s.RIP = (π.pc code 410)) (cmpR64Imm32Effect (π.pc code 410) 9 0x90) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 101, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 99, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 403) (movdqaXmmM128Effect (π.pc code 403) 5 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 3)) [.gpr 4] []) (.reg (.xmm 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 403) (ForAllInputs (DataAlignedLoadPre (π.pc code 403) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 403) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 403) 5 3 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 404) (ForAllInputs (DataStorePre (π.pc code 404) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 404) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 404) 4 3 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 3, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 405) (ForAllInputs (DataStorePre (π.pc code 405) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 405) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 405) 5 (.rip (π.rel32 code 10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 108, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 396) (pxorXmmXmmEffect (π.pc code 396) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (pxorXmmXmmEffect (π.pc code 396) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 397) (ForAllInputs (DataStorePre (π.pc code 397) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 397) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 397) (.base 5 (.d8 0x20)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 398) (ForAllInputs (DataStorePre (π.pc code 398) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 398) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 398) 4 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.exec (π.pc code 399) (ForAllInputs (DataStorePre (π.pc code 399) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 399) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 399) 4 0 (.base 5 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 60) (.out (π.pc code 400) (movR64M64Effect (π.pc code 400) 0 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 400) (ForAllInputs (DataLoadPre (π.pc code 400) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 400) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 400) 0 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 401) (testR64R64Effect (π.pc code 401) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[60, 60]
    (.letOp (n := 63) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (testR64R64Effect (π.pc code 401) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[60, 60]
    (.letOp (n := 64) (.pure (condOp 5)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 107, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 97, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 392) (movR32Imm32Effect (π.pc code 392) 6 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (movR32Imm32Effect (π.pc code 392) 6 8 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 393) (movR32Imm32Effect (π.pc code 393) 5 2 0x5) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 393) (fun s => s.RIP = (π.pc code 393)) (movR32Imm32Effect (π.pc code 393) 5 2 0x5) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 394) (movR32Imm32Effect (π.pc code 394) 5 3 0x5) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 394) (fun s => s.RIP = (π.pc code 394)) (movR32Imm32Effect (π.pc code 394) 5 3 0x5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 59, RegMap.args [(1, 1), (2, 57), (3, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 390) (cmpR64Imm32Effect (π.pc code 390) 9 0x2000) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 390) (cmpR64Imm32Effect (π.pc code 390) 9 0x2000) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (cmpR64Imm32Effect (π.pc code 390) 9 0x2000) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 58, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 95, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b93 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 93)) 55⟩)

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 387) (cmpR64Imm32Effect (π.pc code 387) 9 0x4000) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 387) (cmpR64Imm32Effect (π.pc code 387) 9 0x4000) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 387) (fun s => s.RIP = (π.pc code 387)) (cmpR64Imm32Effect (π.pc code 387) 9 0x4000) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 86, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 93, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 380) (leaR64Effect (π.pc code 380) 2 (.sib 13 (some 13) 0 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13, .gpr 13] []) (.reg (.gpr 2))) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 380) (fun s => s.RIP = (π.pc code 380)) (leaR64Effect (π.pc code 380) 2 (.sib 13 (some 13) 0 (.d8 0x0))) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.out (π.pc code 381) (movR64Imm32Effect (π.pc code 381) 0 0xfffffff0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 381) (fun s => s.RIP = (π.pc code 381)) (movR64Imm32Effect (π.pc code 381) 0 0xfffffff0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 382) (movR32Imm32Effect (π.pc code 382) 5 3 0x2) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (movR32Imm32Effect (π.pc code 382) 5 3 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 383) (subR64R64Effect (π.pc code 383) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 62) (.exec (π.pc code 383) (fun s => s.RIP = (π.pc code 383)) (subR64R64Effect (π.pc code 383) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 63) (.out (π.pc code 384) (andEaxImm32Effect (π.pc code 384) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 384) (fun s => s.RIP = (π.pc code 384)) (andEaxImm32Effect (π.pc code 384) 0xfff) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 385) (leaR64Effect (π.pc code 385) 10 (.sib 2 (some 0) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 0] []) (.reg (.gpr 10))) #v[55, 63]
    (.letOp (n := 66) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (leaR64Effect (π.pc code 385) 10 (.sib 2 (some 0) 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 63]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 63), (1, 1), (2, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 378) (cmpR64Imm32Effect (π.pc code 378) 9 0x8000) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 378) (cmpR64Imm32Effect (π.pc code 378) 9 0x8000) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 378) (fun s => s.RIP = (π.pc code 378)) (cmpR64Imm32Effect (π.pc code 378) 9 0x8000) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 58, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 91, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 374) (movR32R32Effect (π.pc code 374) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (movR32R32Effect (π.pc code 374) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 375) (andR32Imm8Effect (π.pc code 375) 3 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (andR32Imm8Effect (π.pc code 375) 3 0 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (cmpR32Imm8Effect (π.pc code 376) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 58, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 90, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 372) (testR8R8Effect (π.pc code 372) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (testR8R8Effect (π.pc code 372) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 58, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 89, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 370) (cmpR64R64Effect (π.pc code 370) 1 8) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 8] []) (.flag .CF)) #v[1, 8]
    (.letOp (n := 56) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (cmpR64R64Effect (π.pc code 370) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 58, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 88, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 366) (movR32Imm32Effect (π.pc code 366) 6 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 366) (fun s => s.RIP = (π.pc code 366)) (movR32Imm32Effect (π.pc code 366) 6 8 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 367) (movR32Imm32Effect (π.pc code 367) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 367) (fun s => s.RIP = (π.pc code 367)) (movR32Imm32Effect (π.pc code 367) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 368) (movR32Imm32Effect (π.pc code 368) 5 3 0x3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 368) (fun s => s.RIP = (π.pc code 368)) (movR32Imm32Effect (π.pc code 368) 5 3 0x3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 59, RegMap.args [(1, 1), (2, 57), (3, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 364) (cmpR64Imm32Effect (π.pc code 364) 9 0x8000) (EffectPart.reads (.flag .CF) [.gpr 9] []) (.flag .CF)) #v[9]
    (.letOp (n := 56) (.out (π.pc code 364) (cmpR64Imm32Effect (π.pc code 364) 9 0x8000) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (cmpR64Imm32Effect (π.pc code 364) 9 0x8000) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 94, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 86, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 360) (movR32R32Effect (π.pc code 360) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 360) (fun s => s.RIP = (π.pc code 360)) (movR32R32Effect (π.pc code 360) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 361) (andR32Imm8Effect (π.pc code 361) 3 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 361) (fun s => s.RIP = (π.pc code 361)) (andR32Imm8Effect (π.pc code 361) 3 0 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 362) (cmpR32Imm8Effect (π.pc code 362) 3 0 0x2) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 362) (fun s => s.RIP = (π.pc code 362)) (cmpR32Imm8Effect (π.pc code 362) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 92, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 85, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b83 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 83)) 55⟩)

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 357) (cmpR64R64Effect (π.pc code 357) 1 8) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 8] []) (.flag .CF)) #v[1, 8]
    (.letOp (n := 56) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (cmpR64R64Effect (π.pc code 357) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 57, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 83, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 355) (movR32Imm32Effect (π.pc code 355) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 355) (fun s => s.RIP = (π.pc code 355)) (movR32Imm32Effect (π.pc code 355) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 54, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 353) (cmpR64R64Effect (π.pc code 353) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 2]
    (.letOp (n := 56) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (cmpR64R64Effect (π.pc code 353) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 79, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 81, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 350) (ForAllInputs (DataStorePre (π.pc code 350) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 350) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 350) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 351) (addR64Imm8Effect (π.pc code 351) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 351) (fun s => s.RIP = (π.pc code 351)) (addR64Imm8Effect (π.pc code 351) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 352) (ForAllInputs (DataStorePre (π.pc code 352) (fun s => AddrMode.addr (.base 0 (.d8 0xff)) s ((π.pc code 352) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 352) (.base 0 (.d8 0xff)) 0x0) (Reg.operands [.gpr 0] [])) #v[56]
    (.terminate (.br ⟨.local 80, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 347) (leaR64Effect (π.pc code 347) 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 347) (fun s => s.RIP = (π.pc code 347)) (leaR64Effect (π.pc code 347) 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 348) (leaR64Effect (π.pc code 348) 2 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 348) (fun s => s.RIP = (π.pc code 348)) (leaR64Effect (π.pc code 348) 2 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 80, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 345) (xorR32R32Effect (π.pc code 345) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 345) (fun s => s.RIP = (π.pc code 345)) (xorR32R32Effect (π.pc code 345) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 339) (ForAllInputs (DataStorePre (π.pc code 339) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 339) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 339) 0 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[0, 5]
    (.letOp (n := 56) (.out (π.pc code 340) (movR64M64Effect (π.pc code 340) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 340) (ForAllInputs (DataLoadPre (π.pc code 340) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 340) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 340) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 341) (ForAllInputs (DataStorePre (π.pc code 341) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 341) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 341) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[56, 5]
    (.letOp (n := 59) (.exec (π.pc code 342) (ForAllInputs (DataStorePre (π.pc code 342) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 342) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 342) 5 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 56]
    (.letOp (n := 60) (.out (π.pc code 343) (movR64M64Effect (π.pc code 343) 0 (.base 5 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 61) (.exec (π.pc code 343) (ForAllInputs (DataLoadPre (π.pc code 343) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 343) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 343) 0 (.base 5 (.d8 0x8))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 344) (ForAllInputs (DataStorePre (π.pc code 344) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 344) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 344) 5 (.base 0 .none)) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 60]
    (.terminate (.br ⟨.local 77, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 335) (addR64Imm8Effect (π.pc code 335) 14 0xa) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (addR64Imm8Effect (π.pc code 335) 14 0xa) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 336) (movR64M64Effect (π.pc code 336) 0 (.sib 15 (some 14) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 14] []) (.reg (.gpr 0))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 336) (ForAllInputs (DataLoadPre (π.pc code 336) (fun s => AddrMode.addr (.sib 15 (some 14) 3 .none) s ((π.pc code 336) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 336) 0 (.sib 15 (some 14) 3 .none)) (Reg.operands [.gpr 15, .gpr 14] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 337) (testR64R64Effect (π.pc code 337) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 337) (fun s => s.RIP = (π.pc code 337)) (testR64R64Effect (π.pc code 337) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 130, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 55), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 76, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 55), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b74 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 74)) 55⟩ { target := .local 74, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 332) (cmpMImm8Effect (π.pc code 332) 5 64 (.base 5 (.d8 0x0)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 332) (ForAllInputs (DataLoadPre (π.pc code 332) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 332) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 332) 5 64 (.base 5 (.d8 0x0)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 75, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 74, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b72 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 72)) 55⟩ { target := .local 72, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 319) (andR32Imm8Effect (π.pc code 319) 3 2 0xe0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 319) (fun s => s.RIP = (π.pc code 319)) (andR32Imm8Effect (π.pc code 319) 3 2 0xe0) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 320) (orR32R32Effect (π.pc code 320) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 320) (fun s => s.RIP = (π.pc code 320)) (orR32R32Effect (π.pc code 320) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 55]
    (.letOp (n := 59) (.exec (π.pc code 321) (ForAllInputs (DataStorePre (π.pc code 321) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 321) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 321) 3 0 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 1] [])) #v[57, 1]
    (.letOp (n := 60) (.out (π.pc code 322) (movzxR32M16Effect (π.pc code 322) 4 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 61) (.exec (π.pc code 322) (ForAllInputs (DataLoadPre (π.pc code 322) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 322) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 322) 4 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 62) (.out (π.pc code 323) (andAxImm16Effect (π.pc code 323) 0xf000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 323) (fun s => s.RIP = (π.pc code 323)) (andAxImm16Effect (π.pc code 323) 0xf000) (Reg.operands [.gpr 0] [])) #v[60]
    (.letOp (n := 64) (.out (π.pc code 324) (orR32R32Effect (π.pc code 324) 2 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 62]
    (.letOp (n := 65) (.exec (π.pc code 324) (fun s => s.RIP = (π.pc code 324)) (orR32R32Effect (π.pc code 324) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 62]
    (.letOp (n := 66) (.out (π.pc code 325) (movR32M32LowEffect (π.pc code 325) 0 (.base 5 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 67) (.exec (π.pc code 325) (ForAllInputs (DataLoadPre (π.pc code 325) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 325) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 325) 0 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 68) (.exec (π.pc code 326) (ForAllInputs (DataStorePre (π.pc code 326) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 326) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 326) 4 3 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 3, .gpr 5] [])) #v[64, 5]
    (.letOp (n := 69) (.out (π.pc code 327) (subR32Imm8Effect (π.pc code 327) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 327) (fun s => s.RIP = (π.pc code 327)) (subR32Imm8Effect (π.pc code 327) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 328) (cmpMImm8Effect (π.pc code 328) 5 64 (.base 5 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 72) (.exec (π.pc code 328) (ForAllInputs (DataLoadPre (π.pc code 328) (fun s => AddrMode.addr (.base 5 (.d8 0x8)) s ((π.pc code 328) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 328) 5 64 (.base 5 (.d8 0x8)) 0x0) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 73) (.exec (π.pc code 329) (ForAllInputs (DataStorePre (π.pc code 329) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 329) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 329) 0 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[69, 5]
    (.letOp (n := 74) (.pure (condOp 4)) #v[71]
    (.terminate (.condBr (Fin.last 74) ⟨.local 73, RegMap.args [(0, 69), (1, 1), (2, 55), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ ⟨.local 72, RegMap.args [(0, 69), (1, 1), (2, 55), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 307) (orR32Imm8Effect (π.pc code 307) 3 3 0x20) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (orR32Imm8Effect (π.pc code 307) 3 3 0x20) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 308) (ForAllInputs (DataStorePre (π.pc code 308) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 308) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 308) 2 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 2, .gpr 5] [])) #v[2, 5]
    (.letOp (n := 58) (.out (π.pc code 309) (movR32M32LowEffect (π.pc code 309) 2 (.base 5 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 309) (ForAllInputs (DataLoadPre (π.pc code 309) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 309) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 309) 2 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 60) (.out (π.pc code 310) (orR32R32Effect (π.pc code 310) 3 3 12) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 12] []) (.reg (.gpr 3))) #v[55, 12]
    (.letOp (n := 61) (.exec (π.pc code 310) (fun s => s.RIP = (π.pc code 310)) (orR32R32Effect (π.pc code 310) 3 3 12) (Reg.operands [.gpr 3, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 62) (.out (π.pc code 311) (subR32R32Effect (π.pc code 311) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 58]
    (.letOp (n := 63) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (subR32R32Effect (π.pc code 311) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 58]
    (.letOp (n := 64) (.out (π.pc code 312) (subR32Imm8Effect (π.pc code 312) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (subR32Imm8Effect (π.pc code 312) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 313) (ForAllInputs (DataStorePre (π.pc code 313) (fun s => AddrMode.addr (.base 5 (.d8 0x1c)) s ((π.pc code 313) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 313) 0 (.base 5 (.d8 0x1c))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[64, 5]
    (.letOp (n := 67) (.out (π.pc code 314) (movR32R32Effect (π.pc code 314) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (movR32R32Effect (π.pc code 314) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.exec (π.pc code 315) (ForAllInputs (DataStorePre (π.pc code 315) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 315) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 315) 5 (.base 6 .none)) (Reg.operands [.gpr 5, .gpr 6] [])) #v[5, 6]
    (.letOp (n := 70) (.out (π.pc code 316) (movR64M64Effect (π.pc code 316) 1 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 71) (.exec (π.pc code 316) (ForAllInputs (DataLoadPre (π.pc code 316) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 316) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 316) 1 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 72) (.out (π.pc code 317) (andR32Imm8Effect (π.pc code 317) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[67]
    (.letOp (n := 73) (.exec (π.pc code 317) (fun s => s.RIP = (π.pc code 317)) (andR32Imm8Effect (π.pc code 317) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 74) (.out (π.pc code 318) (movzxR32M8Effect (π.pc code 318) 4 2 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[70]
    (.letOp (n := 75) (.exec (π.pc code 318) (ForAllInputs (DataLoadPre (π.pc code 318) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 318) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 318) 4 2 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[70]
    (.terminate (.br ⟨.local 71, RegMap.args [(0, 72), (1, 70), (2, 74), (3, 60), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 294) (movR32Imm32Effect (π.pc code 294) 5 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR32Imm32Effect (π.pc code 294) 5 0 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 295) (ForAllInputs (DataRmwPre (π.pc code 295) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d32 0x1d0)) s ((π.pc code 295) + BitVec.ofNat 64 8)) 8)) (addMREffect (π.pc code 295) 8 64 2 (.sib 15 (some 14) 3 (.d32 0x1d0))) (Reg.operands [.gpr 2, .gpr 15, .gpr 14] [])) #v[2, 15, 14]
    (.letOp (n := 58) (.out (π.pc code 296) (movR32R32Effect (π.pc code 296) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 296) (fun s => s.RIP = (π.pc code 296)) (movR32R32Effect (π.pc code 296) 2 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.out (π.pc code 297) (movR32R32Effect (π.pc code 297) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (movR32R32Effect (π.pc code 297) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 298) (ForAllInputs (DataStorePre (π.pc code 298) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 298) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 298) 6 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 5] [])) #v[6, 5]
    (.letOp (n := 63) (.out (π.pc code 299) (subR32Imm8Effect (π.pc code 299) 3 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (subR32Imm8Effect (π.pc code 299) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.out (π.pc code 300) (andR32Imm8Effect (π.pc code 300) 4 12 0x3f) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 66) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (andR32Imm8Effect (π.pc code 300) 4 12 0x3f) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 67) (.out (π.pc code 301) (shlR32ClEffect (π.pc code 301) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[60, 58]
    (.letOp (n := 68) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (shlR32ClEffect (π.pc code 301) 2 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[60, 58]
    (.letOp (n := 69) (.out (π.pc code 302) (movR32R32Effect (π.pc code 302) 3 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[8]
    (.letOp (n := 70) (.exec (π.pc code 302) (fun s => s.RIP = (π.pc code 302)) (movR32R32Effect (π.pc code 302) 3 1 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 71) (.out (π.pc code 303) (andR32Imm8Effect (π.pc code 303) 3 3 0x1f) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[63]
    (.letOp (n := 72) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (andR32Imm8Effect (π.pc code 303) 3 3 0x1f) (Reg.operands [.gpr 3] [])) #v[63]
    (.letOp (n := 73) (.out (π.pc code 304) (shlR32Effect (π.pc code 304) 4 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[65]
    (.letOp (n := 74) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (shlR32Effect (π.pc code 304) 4 12 6) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 75) (.out (π.pc code 305) (subR32Imm8Effect (π.pc code 305) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 76) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (subR32Imm8Effect (π.pc code 305) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[67]
    (.letOp (n := 77) (.out (π.pc code 306) (shlR32ClEffect (π.pc code 306) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55, 69]
    (.letOp (n := 78) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (shlR32ClEffect (π.pc code 306) 2 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 69]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 77), (1, 69), (2, 75), (3, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 73), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 285) (ForAllInputs (DataRmwPre (π.pc code 285) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 285) + BitVec.ofNat 64 7)) 4)) (addMImm8Effect (π.pc code 285) 7 32 (.rip (π.rel32 code 7)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.out (π.pc code 286) (subR32Imm8Effect (π.pc code 286) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (subR32Imm8Effect (π.pc code 286) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 287) (cmpR32R32Effect (π.pc code 287) 2 0 3) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 3] []) (.flag .SF)) #v[56, 3]
    (.letOp (n := 59) (.out (π.pc code 287) (cmpR32R32Effect (π.pc code 287) 2 0 3) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 3] []) (.flag .OF)) #v[56, 3]
    (.letOp (n := 60) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (cmpR32R32Effect (π.pc code 287) 2 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.letOp (n := 61) (.out (π.pc code 288) (atFlags (condHolds 13) (cmovR32R32Effect (π.pc code 288) 4 0 8)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 0))) #v[56, 8, 58, 59]
    (.letOp (n := 62) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (atFlags (condHolds 13) (cmovR32R32Effect (π.pc code 288) 4 0 8)) (Reg.operands [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[56, 8, 58, 59]
    (.letOp (n := 63) (.out (π.pc code 289) (xorR32R32Effect (π.pc code 289) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (xorR32R32Effect (π.pc code 289) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 290) (movR32R32Effect (π.pc code 290) 2 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 290) (fun s => s.RIP = (π.pc code 290)) (movR32R32Effect (π.pc code 290) 2 7 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 291) (movsxdR64R32Effect (π.pc code 291) 3 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 68) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (movsxdR64R32Effect (π.pc code 291) 3 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 69) (.out (π.pc code 292) (testR32R32Effect (π.pc code 292) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[61, 61]
    (.letOp (n := 70) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (testR32R32Effect (π.pc code 292) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[61, 61]
    (.letOp (n := 71) (.out (π.pc code 293) (atFlags (condHolds 9) (cmovR32R32Effect (π.pc code 293) 3 7 0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 7))) #v[65, 61, 69]
    (.letOp (n := 72) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (atFlags (condHolds 9) (cmovR32R32Effect (π.pc code 293) 3 7 0)) (Reg.operands [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[65, 61, 69]
    (.terminate (.br ⟨.local 69, RegMap.args [(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 71), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 276) (movR64M64Effect (π.pc code 276) 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 276) (ForAllInputs (DataLoadPre (π.pc code 276) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 276) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 276) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 277) (andR64Imm32Effect (π.pc code 277) 10 0xfffff000) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (andR64Imm32Effect (π.pc code 277) 10 0xfffff000) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.out (π.pc code 278) (xorR32R32Effect (π.pc code 278) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (xorR32R32Effect (π.pc code 278) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 279) (leaR32Effect (π.pc code 279) 4 8 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (leaR32Effect (π.pc code 279) 4 8 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 280) (andEaxImm32Effect (π.pc code 280) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (andEaxImm32Effect (π.pc code 280) 0xfff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 281) (orR64R64Effect (π.pc code 281) 10 0) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 0] []) (.reg (.gpr 10))) #v[57, 63]
    (.letOp (n := 66) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (orR64R64Effect (π.pc code 281) 10 0) (Reg.operands [.gpr 10, .gpr 0] [])) #v[57, 63]
    (.letOp (n := 67) (.out (π.pc code 282) (movR32Imm32Effect (π.pc code 282) 5 0 0xff0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 282) (fun s => s.RIP = (π.pc code 282)) (movR32Imm32Effect (π.pc code 282) 5 0 0xff0) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 283) (divR64Effect (π.pc code 283) 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[13, 59, 67]
    (.letOp (n := 70) (.exec (π.pc code 283) (DivPre (fun s => s.RIP = (π.pc code 283)) (fun s => DivDefined ((Operand.reg 2 : Operand 64).read s ++ (Operand.reg 0 : Operand 64).read s) ((Operand.reg 13 : Operand 64).read s))) (divR64Effect (π.pc code 283) 13) (Reg.operands [.gpr 13, .gpr 2, .gpr 0] [])) #v[13, 59, 67]
    (.letOp (n := 71) (.exec (π.pc code 284) (ForAllInputs (DataStorePre (π.pc code 284) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 284) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 284) 10 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 10, .gpr 5] [])) #v[65, 5]
    (.terminate (.br ⟨.local 68, RegMap.args [(0, 69), (3, 3), (4, 4), (5, 5), (6, 6), (8, 61), (9, 9), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 272) (movR64M64Effect (π.pc code 272) 10 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 272) (ForAllInputs (DataLoadPre (π.pc code 272) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 272) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 272) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 273) (cmpR64Imm8Effect (π.pc code 273) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (cmpR64Imm8Effect (π.pc code 273) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 274) (movR64R64Effect (π.pc code 274) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (movR64R64Effect (π.pc code 274) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 96, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 264) (movR64R64Effect (π.pc code 264) 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10] []) (.reg (.gpr 6))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (movR64R64Effect (π.pc code 264) 6 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 265) (xorR32R32Effect (π.pc code 265) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 265) (fun s => s.RIP = (π.pc code 265)) (xorR32R32Effect (π.pc code 265) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 266) (xorR32R32Effect (π.pc code 266) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (xorR32R32Effect (π.pc code 266) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 267) (movR32Imm32Effect (π.pc code 267) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (movR32Imm32Effect (π.pc code 267) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 268) (movR32Imm32Effect (π.pc code 268) 5 1 0x22) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 268) (fun s => s.RIP = (π.pc code 268)) (movR32Imm32Effect (π.pc code 268) 5 1 0x22) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 269) (movR32Imm32Effect (π.pc code 269) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 269) (fun s => s.RIP = (π.pc code 269)) (movR32Imm32Effect (π.pc code 269) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 270) (ForAllInputs (DataStorePre (π.pc code 270) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 270) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 270) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 68) (.out (π.pc code 271) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 272)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 271) (ForAllInputs (DataPushPre (π.pc code 271))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 272)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 272⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 68), (5, 5), (6, 55), (7, 59), (8, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 66, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 262) (movR64R64Effect (π.pc code 262) 10 0) (EffectPart.reads (.reg (.gpr 10)) [.gpr 0] []) (.reg (.gpr 10))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64R64Effect (π.pc code 262) 10 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 263) (movR32Imm32Effect (π.pc code 263) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (movR32Imm32Effect (π.pc code 263) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 65, RegMap.args [(0, 0), (3, 57), (4, 4), (5, 5), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 258) (leaR32Effect (π.pc code 258) 3 2 (.sib 3 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3, .gpr 3] []) (.reg (.gpr 2))) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (leaR32Effect (π.pc code 258) 3 2 (.sib 3 (some 3) 0 .none)) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.out (π.pc code 259) (movsxdR64R32Effect (π.pc code 259) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (movsxdR64R32Effect (π.pc code 259) 3 2 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 260) (cmpR64R64Effect (π.pc code 260) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[1, 57]
    (.letOp (n := 60) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (cmpR64R64Effect (π.pc code 260) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 57]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 256) (cmpRaxImm32Effect (π.pc code 256) 0x3fff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 256) (cmpRaxImm32Effect (π.pc code 256) 0x3fff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (cmpRaxImm32Effect (π.pc code 256) 0x3fff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 63, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 249) (movR64Imm32Effect (π.pc code 249) 0 0xffffffec) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (movR64Imm32Effect (π.pc code 249) 0 0xffffffec) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 250) (leaR64Effect (π.pc code 250) 2 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (leaR64Effect (π.pc code 250) 2 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 251) (subR64R64Effect (π.pc code 251) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (subR64R64Effect (π.pc code 251) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.out (π.pc code 252) (andEaxImm32Effect (π.pc code 252) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 252) (fun s => s.RIP = (π.pc code 252)) (andEaxImm32Effect (π.pc code 252) 0xfff) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 253) (leaR64Effect (π.pc code 253) 0 (.sib 7 (some 0) 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7, .gpr 0] []) (.reg (.gpr 0))) #v[7, 61]
    (.letOp (n := 64) (.exec (π.pc code 253) (fun s => s.RIP = (π.pc code 253)) (leaR64Effect (π.pc code 253) 0 (.sib 7 (some 0) 0 (.d8 0x14))) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 61]
    (.letOp (n := 65) (.out (π.pc code 254) (cmpR64R64Effect (π.pc code 254) 0 2) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 2] []) (.flag .CF)) #v[63, 57]
    (.letOp (n := 66) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (cmpR64R64Effect (π.pc code 254) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[63, 57]
    (.letOp (n := 67) (.pure (condOp 2)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 64, RegMap.args [(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 62, RegMap.args [(0, 63), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 247) (testR8R8Effect (π.pc code 247) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 247) (fun s => s.RIP = (π.pc code 247)) (testR8R8Effect (π.pc code 247) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 65, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 61, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 240) (imulR64R64Effect (π.pc code 240) 4 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13] []) (.reg (.gpr 2))) #v[2, 13]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (imulR64R64Effect (π.pc code 240) 4 2 13) (Reg.operands [.gpr 2, .gpr 13] [])) #v[2, 13]
    (.letOp (n := 57) (.out (π.pc code 241) (movR64Imm32Effect (π.pc code 241) 0 0xfffffff0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movR64Imm32Effect (π.pc code 241) 0 0xfffffff0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 242) (subR64R64Effect (π.pc code 242) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (subR64R64Effect (π.pc code 242) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 243) (andEaxImm32Effect (π.pc code 243) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (andEaxImm32Effect (π.pc code 243) 0xfff) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 244) (leaR64Effect (π.pc code 244) 10 (.sib 2 (some 0) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 0] []) (.reg (.gpr 10))) #v[55, 61]
    (.letOp (n := 64) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (leaR64Effect (π.pc code 244) 10 (.sib 2 (some 0) 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 61]
    (.letOp (n := 65) (.out (π.pc code 245) (testR32R32Effect (π.pc code 245) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 66) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (testR32R32Effect (π.pc code 245) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 65, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 60, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 63), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 237) (cmpR32Imm8Effect (π.pc code 237) 3 3 0x7) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 237) (cmpR32Imm8Effect (π.pc code 237) 3 3 0x7) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 57) (.out (π.pc code 237) (cmpR32Imm8Effect (π.pc code 237) 3 3 0x7) (EffectPart.reads (.flag .OF) [.gpr 3] []) (.flag .OF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (cmpR32Imm8Effect (π.pc code 237) 3 3 0x7) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 238) (movsxdR64R32Effect (π.pc code 238) 3 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (movsxdR64R32Effect (π.pc code 238) 3 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 239) (atFlags (condHolds 14) (setccR8Effect (π.pc code 239) 4 8)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 8))) #v[8, 55, 56, 57]
    (.letOp (n := 62) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (atFlags (condHolds 14) (setccR8Effect (π.pc code 239) 4 8)) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[8, 55, 56, 57]
    (.terminate (.br ⟨.local 59, RegMap.args [(1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 235) (testR8R8Effect (π.pc code 235) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (testR8R8Effect (π.pc code 235) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 84, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 58, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 230) (leaR32Effect (π.pc code 230) 5 0 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (leaR32Effect (π.pc code 230) 5 0 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 231) (cdqeEffect (π.pc code 231) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (cdqeEffect (π.pc code 231) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 232) (addR64M64Effect (π.pc code 232) 1 (.sib 15 (some 0) 3 (.d32 0x1d0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 15, .gpr 0] []) (.reg (.gpr 1))) #v[1, 15, 57]
    (.letOp (n := 60) (.exec (π.pc code 232) (ForAllInputs (DataLoadPre (π.pc code 232) (fun s => AddrMode.addr (.sib 15 (some 0) 3 (.d32 0x1d0)) s ((π.pc code 232) + BitVec.ofNat 64 8)) 8)) (addR64M64Effect (π.pc code 232) 1 (.sib 15 (some 0) 3 (.d32 0x1d0))) (Reg.operands [.gpr 1, .gpr 15, .gpr 0] [])) #v[1, 15, 57]
    (.letOp (n := 61) (.out (π.pc code 233) (cmpR64R64Effect (π.pc code 233) 1 8) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 8] []) (.flag .CF)) #v[59, 8]
    (.letOp (n := 62) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (cmpR64R64Effect (π.pc code 233) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[59, 8]
    (.letOp (n := 63) (.pure (condOp 3)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 58, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 57, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 228) (cmpR32Imm8Effect (π.pc code 228) 4 12 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 228) (cmpR32Imm8Effect (π.pc code 228) 4 12 0x1f) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 57) (.out (π.pc code 228) (cmpR32Imm8Effect (π.pc code 228) 4 12 0x1f) (EffectPart.reads (.flag .OF) [.gpr 12] []) (.flag .OF)) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (cmpR32Imm8Effect (π.pc code 228) 4 12 0x1f) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 82, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 56, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 225) (ForAllInputs (DataStorePre (π.pc code 225) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 225) + BitVec.ofNat 64 6)) 1)) (movM8R8Effect (π.pc code 225) 6 0 (.rip (π.rel32 code 5))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 226) (testR8Imm8Effect (π.pc code 226) 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (testR8Imm8Effect (π.pc code 226) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 87, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 222) (leaR32Effect (π.pc code 222) 3 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (leaR32Effect (π.pc code 222) 3 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 223) (cmpR8Imm8Effect (π.pc code 223) 3 2 0xff) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (cmpR8Imm8Effect (π.pc code 223) 3 2 0xff) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 78, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 54, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 220) (movR32Imm32Effect (π.pc code 220) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (movR32Imm32Effect (π.pc code 220) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 221) (xorR32R32Effect (π.pc code 221) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (xorR32R32Effect (π.pc code 221) 2 6 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 53, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 214) (leaR32Effect (π.pc code 214) 4 6 (.base 11 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 11] []) (.reg (.gpr 6))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (leaR32Effect (π.pc code 214) 4 6 (.base 11 (.d8 0x1))) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 215) (cmpR8Imm8Effect (π.pc code 215) 4 11 0x63) (EffectPart.reads (.flag .CF) [.gpr 11] []) (.flag .CF)) #v[11]
    (.letOp (n := 58) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (cmpR8Imm8Effect (π.pc code 215) 4 11 0x63) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 59) (.out (π.pc code 216) (movR32Imm32Effect (π.pc code 216) 6 10 0xffffff96) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (movR32Imm32Effect (π.pc code 216) 6 10 0xffffff96) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 217) (atFlags (condHolds 3) (cmovR32R32Effect (π.pc code 217) 4 6 10)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 6))) #v[55, 59, 57]
    (.letOp (n := 62) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (atFlags (condHolds 3) (cmovR32R32Effect (π.pc code 217) 4 6 10)) (Reg.operands [.gpr 6, .gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[55, 59, 57]
    (.letOp (n := 63) (.exec (π.pc code 218) (ForAllInputs (DataStorePre (π.pc code 218) (fun s => AddrMode.addr (.sib 15 (some 0) 0 (.d32 0x370)) s ((π.pc code 218) + BitVec.ofNat 64 8)) 1)) (movM8R8Effect (π.pc code 218) 8 6 (.sib 15 (some 0) 0 (.d32 0x370))) (Reg.operands [.gpr 6, .gpr 15, .gpr 0] [])) #v[61, 15, 0]
    (.terminate (.br ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 210) (movzxR32R8Effect (π.pc code 210) 4 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movzxR32R8Effect (π.pc code 210) 4 10 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 211) (subR32R32Effect (π.pc code 211) 3 10 6) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 6] []) (.reg (.gpr 10))) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (subR32R32Effect (π.pc code 211) 3 10 6) (Reg.operands [.gpr 10, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.out (π.pc code 212) (cmpR32Imm8Effect (π.pc code 212) 4 10 0x9) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 212) (cmpR32Imm8Effect (π.pc code 212) 4 10 0x9) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[57]
    (.letOp (n := 61) (.out (π.pc code 212) (cmpR32Imm8Effect (π.pc code 212) 4 10 0x9) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (cmpR32Imm8Effect (π.pc code 212) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[57]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (movR64R64Effect (π.pc code 207) 9 13) (EffectPart.reads (.reg (.gpr 9)) [.gpr 13] []) (.reg (.gpr 9))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (movR64R64Effect (π.pc code 207) 9 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 208) (movR32Imm32Effect (π.pc code 208) 6 8 0x4) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (movR32Imm32Effect (π.pc code 208) 6 8 0x4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 44, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 204) (movR32Imm32Effect (π.pc code 204) 5 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (movR32Imm32Effect (π.pc code 204) 5 2 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 205) (movR32Imm32Effect (π.pc code 205) 5 3 0x2) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (movR32Imm32Effect (π.pc code 205) 5 3 0x2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 42, RegMap.args [(1, 1), (2, 55), (3, 57), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 201) (leaR64Effect (π.pc code 201) 0 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (leaR64Effect (π.pc code 201) 0 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 202) (cmpRaxImm32Effect (π.pc code 202) 0x800) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 202) (cmpRaxImm32Effect (π.pc code 202) 0x800) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (cmpRaxImm32Effect (π.pc code 202) 0x800) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 49, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 48, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 196) (xorR32R32Effect (π.pc code 196) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (xorR32R32Effect (π.pc code 196) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 197) (cmpR8Imm8Effect (π.pc code 197) 4 11 0x63) (EffectPart.reads (.flag .CF) [.gpr 11] []) (.flag .CF)) #v[11]
    (.letOp (n := 58) (.out (π.pc code 197) (cmpR8Imm8Effect (π.pc code 197) 4 11 0x63) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[11]
    (.letOp (n := 59) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (cmpR8Imm8Effect (π.pc code 197) 4 11 0x63) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 60) (.out (π.pc code 198) (atFlags (condHolds 7) (setccR8Effect (π.pc code 198) 4 6)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 6))) #v[55, 57, 58]
    (.letOp (n := 61) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (atFlags (condHolds 7) (setccR8Effect (π.pc code 198) 4 6)) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[55, 57, 58]
    (.letOp (n := 62) (.out (π.pc code 199) (atFlags (condHolds 6) (setccR8Effect (π.pc code 199) 4 10)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 10))) #v[10, 57, 58]
    (.letOp (n := 63) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (atFlags (condHolds 6) (setccR8Effect (π.pc code 199) 4 10)) (Reg.operands [.gpr 10, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[10, 57, 58]
    (.terminate (.br ⟨.local 53, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 60), (7, 7), (8, 8), (9, 9), (10, 62), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (cdqeEffect (π.pc code 191) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (cdqeEffect (π.pc code 191) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 192) (movzxR32M8Effect (π.pc code 192) 9 6 (.sib 15 (some 0) 0 (.d32 0x350))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 0] []) (.reg (.gpr 6))) #v[15, 55]
    (.letOp (n := 58) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.sib 15 (some 0) 0 (.d32 0x350)) s ((π.pc code 192) + BitVec.ofNat 64 9)) 1)) (movzxR32M8Effect (π.pc code 192) 9 6 (.sib 15 (some 0) 0 (.d32 0x350))) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 59) (.out (π.pc code 193) (movzxR32M8Effect (π.pc code 193) 9 11 (.sib 15 (some 0) 0 (.d32 0x370))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 15, .gpr 0] []) (.reg (.gpr 11))) #v[15, 55]
    (.letOp (n := 60) (.exec (π.pc code 193) (ForAllInputs (DataLoadPre (π.pc code 193) (fun s => AddrMode.addr (.sib 15 (some 0) 0 (.d32 0x370)) s ((π.pc code 193) + BitVec.ofNat 64 9)) 1)) (movzxR32M8Effect (π.pc code 193) 9 11 (.sib 15 (some 0) 0 (.d32 0x370))) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 55]
    (.letOp (n := 61) (.out (π.pc code 194) (testR32R32Effect (π.pc code 194) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (testR32R32Effect (π.pc code 194) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[57, 57]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 50, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 46, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 187) (leaR32Effect (π.pc code 187) 5 0 (.sib 12 none 0 (.d8 0xf9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (leaR32Effect (π.pc code 187) 5 0 (.sib 12 none 0 (.d8 0xf9))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 188) (movzxR32M8Effect (π.pc code 188) 7 2 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 188) (ForAllInputs (DataLoadPre (π.pc code 188) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 188) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 188) 7 2 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 189) (cmpR32Imm8Effect (π.pc code 189) 3 0 0x1f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 189) (cmpR32Imm8Effect (π.pc code 189) 3 0 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (cmpR32Imm8Effect (π.pc code 189) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 52, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 45, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (leaR32Effect (π.pc code 185) 8 8 (.abs (some 3) 2 0x0)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (leaR32Effect (π.pc code 185) 8 8 (.abs (some 3) 2 0x0)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 186) (movsxdR64R32Effect (π.pc code 186) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movsxdR64R32Effect (π.pc code 186) 3 8 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.terminate (.br ⟨.local 44, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 180) (movR64R64Effect (π.pc code 180) 9 13) (EffectPart.reads (.reg (.gpr 9)) [.gpr 13] []) (.reg (.gpr 9))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (movR64R64Effect (π.pc code 180) 9 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 181) (imulR64R64Effect (π.pc code 181) 4 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 2] []) (.reg (.gpr 9))) #v[55, 2]
    (.letOp (n := 58) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (imulR64R64Effect (π.pc code 181) 4 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 59) (.out (π.pc code 182) (leaR64Effect (π.pc code 182) 0 (.base 9 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (leaR64Effect (π.pc code 182) 0 (.base 9 (.d8 0x10))) (Reg.operands [.gpr 9] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 183) (cmpRaxImm32Effect (π.pc code 183) 0x800) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 183) (cmpRaxImm32Effect (π.pc code 183) 0x800) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (cmpRaxImm32Effect (π.pc code 183) 0x800) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 98, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 43, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 177) (movsxdR64R32Effect (π.pc code 177) 3 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (movsxdR64R32Effect (π.pc code 177) 3 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 178) (cmpR32Imm8Effect (π.pc code 178) 3 3 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (cmpR32Imm8Effect (π.pc code 178) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 47, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 42, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 173) (movsxdR64R32Effect (π.pc code 173) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (movsxdR64R32Effect (π.pc code 173) 3 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 174) (imulR64R64Effect (π.pc code 174) 4 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[55, 13]
    (.letOp (n := 58) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (imulR64R64Effect (π.pc code 174) 4 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[55, 13]
    (.letOp (n := 59) (.out (π.pc code 175) (cmpRaxImm32Effect (π.pc code 175) 0xfffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 175) (cmpRaxImm32Effect (π.pc code 175) 0xfffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (cmpRaxImm32Effect (π.pc code 175) 0xfffff) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 39, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 41, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 172) (sarR32Effect (π.pc code 172) 2 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (sarR32Effect (π.pc code 172) 2 3 1) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3]
    (.terminate (.br ⟨.local 40, RegMap.args [(1, 1), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b38 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 40, RegMap.args (entryMap (live 38)) 55⟩)

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (leaR32Effect (π.pc code 167) 7 0 (.abs (some 3) 2 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (leaR32Effect (π.pc code 167) 7 0 (.abs (some 3) 2 0x0)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 168) (cdqeEffect (π.pc code 168) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (cdqeEffect (π.pc code 168) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 169) (cmpR64R64Effect (π.pc code 169) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[1, 57]
    (.letOp (n := 60) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (cmpR64R64Effect (π.pc code 169) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 57]
    (.letOp (n := 61) (.pure (condOp 2)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 35, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 38, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (testR8Imm8LowEffect (π.pc code 165) 3 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (testR8Imm8LowEffect (π.pc code 165) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 37, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 164) (sarR32Effect (π.pc code 164) 2 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (sarR32Effect (π.pc code 164) 2 3 1) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3]
    (.terminate (.br ⟨.local 36, RegMap.args [(1, 1), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (movR32R32Effect (π.pc code 159) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR32R32Effect (π.pc code 159) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 160) (leaR64Effect (π.pc code 160) 2 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (leaR64Effect (π.pc code 160) 2 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 161) (andR32Imm8Effect (π.pc code 161) 3 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (andR32Imm8Effect (π.pc code 161) 3 0 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 162) (movzxR32M8Effect (π.pc code 162) 4 3 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2, .gpr 0] []) (.reg (.gpr 3))) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 162) (ForAllInputs (DataLoadPre (π.pc code 162) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 162) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 162) 4 3 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 59]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 61), (4, 4), (5, 5), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 151) (addR64Imm8Effect (π.pc code 151) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (addR64Imm8Effect (π.pc code 151) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 152) (popR64Effect (π.pc code 152) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 152) (popR64Effect (π.pc code 152) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 152) (ForAllInputs (DataPopPre (π.pc code 152))) (popR64Effect (π.pc code 152) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 153) (popR64Effect (π.pc code 153) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 153) (popR64Effect (π.pc code 153) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 153) (ForAllInputs (DataPopPre (π.pc code 153))) (popR64Effect (π.pc code 153) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 154) (popR64Effect (π.pc code 154) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 154) (popR64Effect (π.pc code 154) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 154) (ForAllInputs (DataPopPre (π.pc code 154))) (popR64Effect (π.pc code 154) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 155) (popR64Effect (π.pc code 155) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 155) (popR64Effect (π.pc code 155) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 155) (ForAllInputs (DataPopPre (π.pc code 155))) (popR64Effect (π.pc code 155) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 156) (popR64Effect (π.pc code 156) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 156) (popR64Effect (π.pc code 156) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 156) (ForAllInputs (DataPopPre (π.pc code 156))) (popR64Effect (π.pc code 156) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 157) (popR64Effect (π.pc code 157) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 157) (popR64Effect (π.pc code 157) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 157) (ForAllInputs (DataPopPre (π.pc code 157))) (popR64Effect (π.pc code 157) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 158) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 158) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 158) (ForAllInputs (DataRetPre (π.pc code 158))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 144) (movR32R32Effect (π.pc code 144) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (movR32R32Effect (π.pc code 144) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 145) (leaR64Effect (π.pc code 145) 2 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (leaR64Effect (π.pc code 145) 2 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 146) (negR32Effect (π.pc code 146) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (negR32Effect (π.pc code 146) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 147) (andR32R32Effect (π.pc code 147) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[59, 1]
    (.letOp (n := 62) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (andR32R32Effect (π.pc code 147) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[59, 1]
    (.letOp (n := 63) (.out (π.pc code 148) (imulR32R32Imm32Effect (π.pc code 148) 6 0 0 0x76be629) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (imulR32R32Imm32Effect (π.pc code 148) 6 0 0 0x76be629) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 149) (shrR32Effect (π.pc code 149) 3 0 27) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (shrR32Effect (π.pc code 149) 3 0 27) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 150) (movsxR32M8Effect (π.pc code 150) 4 0 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[57, 65]
    (.letOp (n := 68) (.exec (π.pc code 150) (ForAllInputs (DataLoadPre (π.pc code 150) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 150) + BitVec.ofNat 64 4)) 1)) (movsxR32M8Effect (π.pc code 150) 4 0 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 65]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 67), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 137) (movR32R32Effect (π.pc code 137) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (movR32R32Effect (π.pc code 137) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 138) (negR32Effect (π.pc code 138) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (negR32Effect (π.pc code 138) 2 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 139) (andR32R32Effect (π.pc code 139) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (andR32R32Effect (π.pc code 139) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.out (π.pc code 140) (subR32R32Effect (π.pc code 140) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 59]
    (.letOp (n := 62) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (subR32R32Effect (π.pc code 140) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 59]
    (.letOp (n := 63) (.exec (π.pc code 141) (ForAllInputs (DataStorePre (π.pc code 141) (fun s => AddrMode.addr (.base 2 (.d8 0x18)) s ((π.pc code 141) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 141) 0 (.base 2 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[61, 2]
    (.letOp (n := 64) (.out (π.pc code 142) (testR32R32Effect (π.pc code 142) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 65) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (testR32R32Effect (π.pc code 142) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[59, 59]
    (.letOp (n := 66) (.pure (condOp 4)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 131, RegMap.args [(0, 61), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 32, RegMap.args [(0, 61), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (movR64R64Effect (π.pc code 136) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movR64R64Effect (π.pc code 136) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (movzxR32M16Effect (π.pc code 130) 4 2 (.base 6 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 130) (ForAllInputs (DataLoadPre (π.pc code 130) (fun s => AddrMode.addr (.base 6 (.d8 0x20)) s ((π.pc code 130) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 130) 4 2 (.base 6 (.d8 0x20))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 131) (shrR16Effect (π.pc code 131) 4 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (shrR16Effect (π.pc code 131) 4 2 6) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 132) (andR32Imm8Effect (π.pc code 132) 3 2 0x3f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (andR32Imm8Effect (π.pc code 132) 3 2 0x3f) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 133) (leaR32Effect (π.pc code 133) 3 1 (.base 2 (.d8 0xf9))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (leaR32Effect (π.pc code 133) 3 1 (.base 2 (.d8 0xf9))) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 134) (cmpR32Imm8Effect (π.pc code 134) 3 1 0x1f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 134) (cmpR32Imm8Effect (π.pc code 134) 3 1 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (cmpR32Imm8Effect (π.pc code 134) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 6)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 15, RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (movzxR32M8Effect (π.pc code 118) 5 0 (.base 10 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.base 10 (.d8 0x20)) s ((π.pc code 118) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 118) 5 0 (.base 10 (.d8 0x20))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 119) (movzxR32M8Effect (π.pc code 119) 5 2 (.base 8 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 119) (ForAllInputs (DataLoadPre (π.pc code 119) (fun s => AddrMode.addr (.base 8 (.d8 0x8)) s ((π.pc code 119) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 119) 5 2 (.base 8 (.d8 0x8))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 120) (andR32Imm8Effect (π.pc code 120) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (andR32Imm8Effect (π.pc code 120) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 121) (addR32Imm8Effect (π.pc code 121) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (addR32Imm8Effect (π.pc code 121) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 122) (cmpR32R32Effect (π.pc code 122) 2 0 6) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 6] []) (.flag .ZF)) #v[61, 6]
    (.letOp (n := 64) (.out (π.pc code 122) (cmpR32R32Effect (π.pc code 122) 2 0 6) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 6] []) (.flag .SF)) #v[61, 6]
    (.letOp (n := 65) (.out (π.pc code 122) (cmpR32R32Effect (π.pc code 122) 2 0 6) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 6] []) (.flag .OF)) #v[61, 6]
    (.letOp (n := 66) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (cmpR32R32Effect (π.pc code 122) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[61, 6]
    (.letOp (n := 67) (.out (π.pc code 123) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 123) 3 0 6)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 0))) #v[61, 6, 63, 64, 65]
    (.letOp (n := 68) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 123) 3 0 6)) (Reg.operands [.gpr 0, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[61, 6, 63, 64, 65]
    (.letOp (n := 69) (.out (π.pc code 124) (andR32Imm8Effect (π.pc code 124) 3 2 0xe0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 70) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (andR32Imm8Effect (π.pc code 124) 3 2 0xe0) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 71) (.out (π.pc code 125) (subR32Imm8Effect (π.pc code 125) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (subR32Imm8Effect (π.pc code 125) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 126) (andR32Imm8Effect (π.pc code 126) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (andR32Imm8Effect (π.pc code 126) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 127) (orR32R32Effect (π.pc code 127) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[73, 69]
    (.letOp (n := 76) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (orR32R32Effect (π.pc code 127) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[73, 69]
    (.letOp (n := 77) (.exec (π.pc code 128) (ForAllInputs (DataStorePre (π.pc code 128) (fun s => AddrMode.addr (.base 8 (.d8 0x8)) s ((π.pc code 128) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 128) 4 0 (.base 8 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 8] [])) #v[75, 8]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 75), (2, 69), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (leaR32Effect (π.pc code 113) 4 1 (.sib 9 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 9, .gpr 2] []) (.reg (.gpr 1))) #v[9, 2]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (leaR32Effect (π.pc code 113) 4 1 (.sib 9 (some 2) 0 .none)) (Reg.operands [.gpr 9, .gpr 2] [])) #v[9, 2]
    (.letOp (n := 57) (.out (π.pc code 114) (leaR32Effect (π.pc code 114) 3 0 (.base 1 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (leaR32Effect (π.pc code 114) 3 0 (.base 1 (.d8 0xff))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 115) (xorR32R32Effect (π.pc code 115) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 2]
    (.letOp (n := 60) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (xorR32R32Effect (π.pc code 115) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 61) (.out (π.pc code 116) (cmpEaxImm32Effect (π.pc code 116) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 116) (cmpEaxImm32Effect (π.pc code 116) 0xfff) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[59]
    (.letOp (n := 63) (.out (π.pc code 116) (cmpEaxImm32Effect (π.pc code 116) 0xfff) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (cmpEaxImm32Effect (π.pc code 116) 0xfff) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.pure (condOp 14)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 26, RegMap.args [(0, 59), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 28, RegMap.args [(0, 59), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (addR32Imm8Effect (π.pc code 111) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (addR32Imm8Effect (π.pc code 111) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 112) (movR32R32Effect (π.pc code 112) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (movR32R32Effect (π.pc code 112) 2 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 27, RegMap.args [(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (movzxR32M16Effect (π.pc code 100) 5 0 (.base 10 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 100) (ForAllInputs (DataLoadPre (π.pc code 100) (fun s => AddrMode.addr (.base 10 (.d8 0x20)) s ((π.pc code 100) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 100) 5 0 (.base 10 (.d8 0x20))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 101) (leaR64Effect (π.pc code 101) 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (leaR64Effect (π.pc code 101) 2 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 102) (leaR32Effect (π.pc code 102) 4 6 (.base 9 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 60) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (leaR32Effect (π.pc code 102) 4 6 (.base 9 (.d8 0x2))) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 61) (.out (π.pc code 103) (shrR16Effect (π.pc code 103) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (shrR16Effect (π.pc code 103) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 104) (andR32Imm8Effect (π.pc code 104) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (andR32Imm8Effect (π.pc code 104) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 105) (movzxR32M16Effect (π.pc code 105) 5 9 (.sib 2 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2, .gpr 0] []) (.reg (.gpr 9))) #v[57, 63]
    (.letOp (n := 66) (.exec (π.pc code 105) (ForAllInputs (DataLoadPre (π.pc code 105) (fun s => AddrMode.addr (.sib 2 (some 0) 1 .none) s ((π.pc code 105) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 105) 5 9 (.sib 2 (some 0) 1 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 63]
    (.letOp (n := 67) (.out (π.pc code 106) (movR32R32Effect (π.pc code 106) 2 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR32R32Effect (π.pc code 106) 2 2 6) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 69) (.out (π.pc code 107) (shlR32Effect (π.pc code 107) 4 9 4) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 9))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (shlR32Effect (π.pc code 107) 4 9 4) (Reg.operands [.gpr 9, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 108) (imulR32R32Effect (π.pc code 108) 4 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 9] []) (.reg (.gpr 2))) #v[67, 69]
    (.letOp (n := 72) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (imulR32R32Effect (π.pc code 108) 4 2 9) (Reg.operands [.gpr 2, .gpr 9] [])) #v[67, 69]
    (.letOp (n := 73) (.out (π.pc code 109) (addR32Imm8Effect (π.pc code 109) 3 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (addR32Imm8Effect (π.pc code 109) 3 2 0x10) (Reg.operands [.gpr 2] [])) #v[71]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 63), (2, 73), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 69), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (movR64M64Effect (π.pc code 96) 6 (.base 6 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 96) (ForAllInputs (DataLoadPre (π.pc code 96) (fun s => AddrMode.addr (.base 6 (.d8 0x8)) s ((π.pc code 96) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 96) 6 (.base 6 (.d8 0x8))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 97) (ForAllInputs (DataStorePre (π.pc code 97) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d8 0x50)) s ((π.pc code 97) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 97) 6 (.sib 15 (some 14) 3 (.d8 0x50))) (Reg.operands [.gpr 6, .gpr 15, .gpr 14] [])) #v[55, 15, 14]
    (.letOp (n := 58) (.out (π.pc code 98) (movR32M32LowEffect (π.pc code 98) 2 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 98) (ForAllInputs (DataLoadPre (π.pc code 98) (fun s => AddrMode.addr (.base 6 (.d8 0x1c)) s ((π.pc code 98) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 98) 2 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[55]
    (.terminate (.br ⟨.local 5, RegMap.args [(2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (andR32Imm8Effect (π.pc code 94) 3 1 0x20) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (andR32Imm8Effect (π.pc code 94) 3 1 0x20) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 24, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.sib 15 (some 1) 3 .none) s ((π.pc code 92) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 92) (.sib 15 (some 1) 3 .none) 0x0) (Reg.operands [.gpr 15, .gpr 1] [])) #v[15, 1]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movR64M64Effect (π.pc code 89) 0 (.base 2 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 89) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 89) 0 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 90) (ForAllInputs (DataStorePre (π.pc code 90) (fun s => AddrMode.addr (.sib 15 (some 1) 3 .none) s ((π.pc code 90) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 90) 0 (.sib 15 (some 1) 3 .none)) (Reg.operands [.gpr 0, .gpr 15, .gpr 1] [])) #v[55, 15, 1]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b20 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 131, RegMap.args (entryMap (live 20)) 55⟩)

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (pxorXmmXmmEffect (π.pc code 83) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (pxorXmmXmmEffect (π.pc code 83) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 84) (ForAllInputs (DataStorePre (π.pc code 84) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 84) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 84) 3 0 (.base 2 .none)) (Reg.operands [.xmm 0, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 58) (.out (π.pc code 85) (movR64M64Effect (π.pc code 85) 6 (.sib 15 (some 14) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15, .gpr 14] []) (.reg (.gpr 6))) #v[15, 14]
    (.letOp (n := 59) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d8 0x50)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 85) 6 (.sib 15 (some 14) 3 (.d8 0x50))) (Reg.operands [.gpr 15, .gpr 14] [])) #v[15, 14]
    (.letOp (n := 60) (.out (π.pc code 86) (testR64R64Effect (π.pc code 86) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[58, 58]
    (.letOp (n := 61) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (testR64R64Effect (π.pc code 86) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[58, 58]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 60), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 60), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movR64M64Effect (π.pc code 77) 0 (.base 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 77) (ForAllInputs (DataLoadPre (π.pc code 77) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 77) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 77) 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 78) (ForAllInputs (DataStorePre (π.pc code 78) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 78) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 78) 6 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 55]
    (.letOp (n := 58) (.out (π.pc code 79) (movR64M64Effect (π.pc code 79) 0 (.base 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 79) (ForAllInputs (DataLoadPre (π.pc code 79) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 79) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 79) 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 80) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 80) 0 (.base 6 .none)) (Reg.operands [.gpr 0, .gpr 6] [])) #v[58, 6]
    (.letOp (n := 61) (.out (π.pc code 81) (cmpR64M64Effect (π.pc code 81) 2 (.sib 15 (some 1) 3 .none)) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 15, .gpr 1] []) (.flag .ZF)) #v[2, 15, 1]
    (.letOp (n := 62) (.exec (π.pc code 81) (ForAllInputs (DataLoadPre (π.pc code 81) (fun s => AddrMode.addr (.sib 15 (some 1) 3 .none) s ((π.pc code 81) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 81) 2 (.sib 15 (some 1) 3 .none)) (Reg.operands [.gpr 2, .gpr 15, .gpr 1] [])) #v[2, 15, 1]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 21, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 19, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (cmpR64R64Effect (π.pc code 75) 2 6) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 6] []) (.flag .ZF)) #v[2, 6]
    (.letOp (n := 56) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (cmpR64R64Effect (π.pc code 75) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[2, 6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (subR32Imm8Effect (π.pc code 72) 3 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (subR32Imm8Effect (π.pc code 72) 3 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.sib 15 (some 2) 0 (.d32 0x370)) s ((π.pc code 73) + BitVec.ofNat 64 8)) 1)) (movM8R8Effect (π.pc code 73) 8 1 (.sib 15 (some 2) 0 (.d32 0x370))) (Reg.operands [.gpr 1, .gpr 15, .gpr 2] [])) #v[55, 15, 2]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (subR32Imm8Effect (π.pc code 67) 3 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (subR32Imm8Effect (π.pc code 67) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 68) (movsxdR64R32Effect (π.pc code 68) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (movsxdR64R32Effect (π.pc code 68) 3 2 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 69) (movzxR32M8Effect (π.pc code 69) 9 1 (.sib 15 (some 2) 0 (.d32 0x370))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 15, .gpr 2] []) (.reg (.gpr 1))) #v[15, 57]
    (.letOp (n := 60) (.exec (π.pc code 69) (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.sib 15 (some 2) 0 (.d32 0x370)) s ((π.pc code 69) + BitVec.ofNat 64 9)) 1)) (movzxR32M8Effect (π.pc code 69) 9 1 (.sib 15 (some 2) 0 (.d32 0x370))) (Reg.operands [.gpr 15, .gpr 2] [])) #v[15, 57]
    (.letOp (n := 61) (.out (π.pc code 70) (testR8R8Effect (π.pc code 70) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (testR8R8Effect (π.pc code 70) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[59, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 30, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 14)) 55⟩ { target := .local 14, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (movR32R32Effect (π.pc code 62) 3 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movR32R32Effect (π.pc code 62) 3 0 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 63) (andR32R32Effect (π.pc code 63) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[55, 2]
    (.letOp (n := 58) (.out (π.pc code 63) (andR32R32Effect (π.pc code 63) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[55, 2]
    (.letOp (n := 59) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (andR32R32Effect (π.pc code 63) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 60) (.exec (π.pc code 64) (ForAllInputs (DataStorePre (π.pc code 64) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 64) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 64) 0 (.base 6 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 61) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 61) ⟨.local 29, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 14, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR32M32LowEffect (π.pc code 55) 2 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.base 6 (.d8 0x1c)) s ((π.pc code 55) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 55) 2 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 56) (movR32R32Effect (π.pc code 56) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR32R32Effect (π.pc code 56) 2 1 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 57) (movR32R32Effect (π.pc code 57) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR32R32Effect (π.pc code 57) 2 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 58) (andR32R32Effect (π.pc code 58) 3 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8] []) (.reg (.gpr 1))) #v[57, 8]
    (.letOp (n := 62) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (andR32R32Effect (π.pc code 58) 3 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[57, 8]
    (.letOp (n := 63) (.out (π.pc code 59) (cmpxchgMRAtEffect (π.pc code 59) 5 32 1 (.base 9 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 0, .gpr 9] []) (.reg (.gpr 0))) #v[61, 59, 9]
    (.letOp (n := 64) (.exec (π.pc code 59) (ForAllInputs (DataLockedRmwPre (π.pc code 59) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 59) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 59) 5 32 1 (.base 9 .none)) (Reg.operands [.gpr 1, .gpr 0, .gpr 9] [])) #v[61, 59, 9]
    (.letOp (n := 65) (.out (π.pc code 60) (cmpR32R32Effect (π.pc code 60) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[55, 63]
    (.letOp (n := 66) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (cmpR32R32Effect (π.pc code 60) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 63]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 12, RegMap.args [(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 13, RegMap.args [(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 49) (movR32Imm32Effect (π.pc code 49) 6 8 0x2) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movR32Imm32Effect (π.pc code 49) 6 8 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 50) (leaR64Effect (π.pc code 50) 9 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6] []) (.reg (.gpr 9))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (leaR64Effect (π.pc code 50) 9 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 51) (movzxR32M8Effect (π.pc code 51) 4 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 51) (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 51) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 51) 4 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 52) (shlR32ClEffect (π.pc code 52) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (shlR32ClEffect (π.pc code 52) 3 8) (Reg.operands [.gpr 8, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 53) (leaR32Effect (π.pc code 53) 4 10 (.base 8 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 8] []) (.reg (.gpr 10))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR32Effect (π.pc code 53) 4 10 (.base 8 (.d8 0xff))) (Reg.operands [.gpr 8] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 54) (negR32Effect (π.pc code 54) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (negR32Effect (π.pc code 54) 3 8) (Reg.operands [.gpr 8] [])) #v[63]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 67), (9, 59), (10, 65), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 10)) 55⟩ { target := .local 10, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR32M32LowEffect (π.pc code 44) 0 (.base 6 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 44) (ForAllInputs (DataLoadPre (π.pc code 44) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 44) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 44) 0 (.base 6 (.d8 0x18))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 45) (testR32R32Effect (π.pc code 45) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (testR32R32Effect (π.pc code 45) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movR64R64Effect (π.pc code 43) 6 10) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10] []) (.reg (.gpr 6))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR64R64Effect (π.pc code 43) 6 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.terminate (.br ⟨.local 9, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.sib 15 (some 14) 3 (.d8 0x50)) s ((π.pc code 42) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 42) 10 (.sib 15 (some 14) 3 (.d8 0x50))) (Reg.operands [.gpr 10, .gpr 15, .gpr 14] [])) #v[10, 15, 14]
    (.terminate (.br ⟨.local 8, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 10 (.base 6 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 6] []) (.reg (.gpr 10))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 6 (.d8 0x8)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 39) 10 (.base 6 (.d8 0x8))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 40) (cmpR64R64Effect (π.pc code 40) 6 10) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 10] []) (.flag .ZF)) #v[6, 55]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (cmpR64R64Effect (π.pc code 40) 6 10) (Reg.operands [.gpr 6, .gpr 10] [])) #v[6, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 25, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movR64M64Effect (π.pc code 30) 8 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6] []) (.reg (.gpr 8))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 30) 8 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 31) (movR32Imm32Effect (π.pc code 31) 5 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32Imm32Effect (π.pc code 31) 5 0 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 32) (movzxR32M8Effect (π.pc code 32) 5 1 (.base 8 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.base 8 (.d8 0x8)) s ((π.pc code 32) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 32) 5 1 (.base 8 (.d8 0x8))) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 33) (shlR32ClEffect (π.pc code 33) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (shlR32ClEffect (π.pc code 33) 2 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 59]
    (.letOp (n := 63) (.out (π.pc code 34) (movR32R32Effect (π.pc code 34) 3 9 1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 1] []) (.reg (.gpr 9))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32R32Effect (π.pc code 34) 3 9 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 35) (subR32Imm8Effect (π.pc code 35) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (subR32Imm8Effect (π.pc code 35) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 36) (andR32Imm8Effect (π.pc code 36) 4 9 0x1f) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (andR32Imm8Effect (π.pc code 36) 4 9 0x1f) (Reg.operands [.gpr 9] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 37) (testR32R32Effect (π.pc code 37) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[65, 2]
    (.letOp (n := 70) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (testR32R32Effect (π.pc code 37) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 2]
    (.letOp (n := 71) (.pure (condOp 5)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 9, RegMap.args [(0, 65), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 67), (11, 11), (12, 12), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 6, RegMap.args [(0, 65), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 67), (11, 11), (12, 12), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movzxR32M8Effect (π.pc code 23) 4 1 (.base 6 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 6 (.d8 0x20)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 23) 4 1 (.base 6 (.d8 0x20))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 24) (movR32Imm32Effect (π.pc code 24) 5 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32Imm32Effect (π.pc code 24) 5 0 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 25) (movR32M32LowEffect (π.pc code 25) 2 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 6 (.d8 0x1c)) s ((π.pc code 25) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 25) 2 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 26) (shlR32ClEffect (π.pc code 26) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 62) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (shlR32ClEffect (π.pc code 26) 2 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 55]
    (.letOp (n := 63) (.out (π.pc code 27) (subR32Imm8Effect (π.pc code 27) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (subR32Imm8Effect (π.pc code 27) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 28) (cmpR32R32Effect (π.pc code 28) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[59, 63]
    (.letOp (n := 66) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR32R32Effect (π.pc code 28) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[59, 63]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 23, RegMap.args [(0, 63), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 5, RegMap.args [(0, 63), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.sib 15 (some 1) 3 .none) s ((π.pc code 22) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 22) 6 (.sib 15 (some 1) 3 .none)) (Reg.operands [.gpr 6, .gpr 15, .gpr 1] [])) #v[6, 15, 1]
    (.terminate (.br ⟨.local 4, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR32M32LowEffect (π.pc code 18) 0 (.base 2 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 2 (.d8 0x1c)) s ((π.pc code 18) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 18) 0 (.base 2 (.d8 0x1c))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 19) (movR64M64Effect (π.pc code 19) 6 (.base 2 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 19) 6 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 20) (testR32R32Effect (π.pc code 20) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (testR32R32Effect (π.pc code 20) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR32M32LowEffect (π.pc code 15) 0 (.base 2 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 2 (.d8 0x18)) s ((π.pc code 15) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 15) 0 (.base 2 (.d8 0x18))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 16) (testR32R32Effect (π.pc code 16) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (testR32R32Effect (π.pc code 16) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR64Effect (π.pc code 1) 15 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR64Effect (π.pc code 1) 15 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 14 7) (EffectPart.reads (.reg (.gpr 14)) [.gpr 7] []) (.reg (.gpr 14))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 14 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 67) (.out (π.pc code 6) (leaR64Effect (π.pc code 6) 1 (.base 14 (.d8 0xa))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (leaR64Effect (π.pc code 6) 1 (.base 14 (.d8 0xa))) (Reg.operands [.gpr 14] [])) #v[61]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[65, 12]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[65, 12]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 12 14) (EffectPart.reads (.reg (.gpr 12)) [.gpr 14] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 12 14) (Reg.operands [.gpr 14] [])) #v[61]
    (.letOp (n := 73) (.out (π.pc code 9) (pushR64Effect (π.pc code 9) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[69, 5]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataPushPre (π.pc code 9))) (pushR64Effect (π.pc code 9) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[69, 5]
    (.letOp (n := 75) (.out (π.pc code 10) (pushR64Effect (π.pc code 10) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[73, 3]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (pushR64Effect (π.pc code 10) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[73, 3]
    (.letOp (n := 77) (.out (π.pc code 11) (subR64Imm8Effect (π.pc code 11) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (subR64Imm8Effect (π.pc code 11) 4 0x28) (Reg.operands [.gpr 4] [])) #v[75]
    (.letOp (n := 79) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 2 (.sib 15 (some 1) 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15, .gpr 1] []) (.reg (.gpr 2))) #v[57, 67]
    (.letOp (n := 80) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.sib 15 (some 1) 3 .none) s ((π.pc code 12) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 12) 2 (.sib 15 (some 1) 3 .none)) (Reg.operands [.gpr 15, .gpr 1] [])) #v[57, 67]
    (.letOp (n := 81) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[79, 79]
    (.letOp (n := 82) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[79, 79]
    (.letOp (n := 83) (.pure (condOp 4)) #v[81]
    (.terminate (.condBr (Fin.last 83) ⟨.local 131, RegMap.args [(0, 0), (1, 67), (2, 79), (3, 3), (4, 77), (5, 5), (6, 6), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 71), (13, 13), (14, 61), (15, 57), (19, 81), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 67), (2, 79), (3, 3), (4, 77), (5, 5), (6, 6), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 71), (13, 13), (14, 61), (15, 57), (19, 81), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))))))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) (.node (b127 π) .nil .nil) .nil) (.node (b95 π) .nil .nil)) (.node (b47 π) (.node
    (b79 π) .nil .nil) (.node (b111 π) .nil .nil))) (.node (b23 π) (.node (b39 π) (.node (b71 π)
    (.node (b135 π) .nil .nil) .nil) (.node (b103 π) .nil .nil)) (.node (b55 π) (.node
    (b87 π) .nil .nil) (.node (b119 π) .nil .nil)))) (.node (b11 π) (.node (b19 π) (.node (b35 π)
    (.node (b67 π) (.node (b131 π) .nil .nil) .nil) (.node (b99 π) .nil .nil)) (.node (b51 π)
    (.node (b83 π) .nil .nil) (.node (b115 π) .nil .nil))) (.node (b27 π) (.node (b43 π) (.node
    (b75 π) .nil .nil) (.node (b107 π) .nil .nil)) (.node (b59 π) (.node (b91 π) .nil .nil) (.node
    (b123 π) .nil .nil))))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) (.node
    (b65 π) (.node (b129 π) .nil .nil) .nil) (.node (b97 π) .nil .nil)) (.node (b49 π) (.node
    (b81 π) .nil .nil) (.node (b113 π) .nil .nil))) (.node (b25 π) (.node (b41 π) (.node
    (b73 π) .nil .nil) (.node (b105 π) .nil .nil)) (.node (b57 π) (.node (b89 π) .nil .nil) (.node
    (b121 π) .nil .nil)))) (.node (b13 π) (.node (b21 π) (.node (b37 π) (.node (b69 π) (.node
    (b133 π) .nil .nil) .nil) (.node (b101 π) .nil .nil)) (.node (b53 π) (.node (b85 π) .nil .nil)
    (.node (b117 π) .nil .nil))) (.node (b29 π) (.node (b45 π) (.node (b77 π) .nil .nil) (.node
    (b109 π) .nil .nil)) (.node (b61 π) (.node (b93 π) .nil .nil) (.node (b125 π) .nil .nil))))))
    (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node (b64 π) (.node
    (b128 π) .nil .nil) .nil) (.node (b96 π) .nil .nil)) (.node (b48 π) (.node (b80 π) .nil .nil)
    (.node (b112 π) .nil .nil))) (.node (b24 π) (.node (b40 π) (.node (b72 π) (.node
    (b136 π) .nil .nil) .nil) (.node (b104 π) .nil .nil)) (.node (b56 π) (.node (b88 π) .nil .nil)
    (.node (b120 π) .nil .nil)))) (.node (b12 π) (.node (b20 π) (.node (b36 π) (.node (b68 π)
    (.node (b132 π) .nil .nil) .nil) (.node (b100 π) .nil .nil)) (.node (b52 π) (.node
    (b84 π) .nil .nil) (.node (b116 π) .nil .nil))) (.node (b28 π) (.node (b44 π) (.node
    (b76 π) .nil .nil) (.node (b108 π) .nil .nil)) (.node (b60 π) (.node (b92 π) .nil .nil) (.node
    (b124 π) .nil .nil))))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) (.node
    (b66 π) (.node (b130 π) .nil .nil) .nil) (.node (b98 π) .nil .nil)) (.node (b50 π) (.node
    (b82 π) .nil .nil) (.node (b114 π) .nil .nil))) (.node (b26 π) (.node (b42 π) (.node
    (b74 π) .nil .nil) (.node (b106 π) .nil .nil)) (.node (b58 π) (.node (b90 π) .nil .nil) (.node
    (b122 π) .nil .nil)))) (.node (b14 π) (.node (b22 π) (.node (b38 π) (.node (b70 π) (.node
    (b134 π) .nil .nil) .nil) (.node (b102 π) .nil .nil)) (.node (b54 π) (.node (b86 π) .nil .nil)
    (.node (b118 π) .nil .nil))) (.node (b30 π) (.node (b46 π) (.node (b78 π) .nil .nil) (.node
    (b110 π) .nil .nil)) (.node (b62 π) (.node (b94 π) .nil .nil) (.node (b126 π) .nil .nil)))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"alloc_slot", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406d00 : Nat := 0
noncomputable abbrev block_0x406d2f : Nat := 1
noncomputable abbrev block_0x406d3a : Nat := 2
noncomputable abbrev block_0x406d49 : Nat := 3
noncomputable abbrev block_0x406d4d : Nat := 4
noncomputable abbrev block_0x406d66 : Nat := 5
noncomputable abbrev block_0x406d84 : Nat := 6
noncomputable abbrev block_0x406d91 : Nat := 7
noncomputable abbrev block_0x406d96 : Nat := 8
noncomputable abbrev block_0x406d99 : Nat := 9
noncomputable abbrev block_0x406da0 : Nat := 10
noncomputable abbrev block_0x406da1 : Nat := 11
noncomputable abbrev block_0x406dbd : Nat := 12
noncomputable abbrev block_0x406dd0 : Nat := 13
noncomputable abbrev block_0x406dde : Nat := 14
noncomputable abbrev block_0x406df6 : Nat := 15
noncomputable abbrev block_0x406e0d : Nat := 16
noncomputable abbrev block_0x406e1d : Nat := 17
noncomputable abbrev block_0x406e22 : Nat := 18
noncomputable abbrev block_0x406e35 : Nat := 19
noncomputable abbrev block_0x406e4a : Nat := 20
noncomputable abbrev block_0x406e4f : Nat := 21
noncomputable abbrev block_0x406e59 : Nat := 22
noncomputable abbrev block_0x406e63 : Nat := 23
noncomputable abbrev block_0x406e6c : Nat := 24
noncomputable abbrev block_0x406e7d : Nat := 25
noncomputable abbrev block_0x406ec0 : Nat := 26
noncomputable abbrev block_0x406ec5 : Nat := 27
noncomputable abbrev block_0x406ed5 : Nat := 28
noncomputable abbrev block_0x406efe : Nat := 29
noncomputable abbrev block_0x406f15 : Nat := 30
noncomputable abbrev block_0x406f18 : Nat := 31
noncomputable abbrev block_0x406f2b : Nat := 32
noncomputable abbrev block_0x406f45 : Nat := 33
noncomputable abbrev block_0x406f54 : Nat := 34
noncomputable abbrev block_0x406f80 : Nat := 35
noncomputable abbrev block_0x406f82 : Nat := 36
noncomputable abbrev block_0x406f87 : Nat := 37
noncomputable abbrev block_0x406f95 : Nat := 38
noncomputable abbrev block_0x406fa0 : Nat := 39
noncomputable abbrev block_0x406fa2 : Nat := 40
noncomputable abbrev block_0x406fb1 : Nat := 41
noncomputable abbrev block_0x406fb9 : Nat := 42
noncomputable abbrev block_0x406fd0 : Nat := 43
noncomputable abbrev block_0x406fdb : Nat := 44
noncomputable abbrev block_0x406fec : Nat := 45
noncomputable abbrev block_0x407004 : Nat := 46
noncomputable abbrev block_0x407014 : Nat := 47
noncomputable abbrev block_0x407020 : Nat := 48
noncomputable abbrev block_0x40702c : Nat := 49
noncomputable abbrev block_0x407037 : Nat := 50
noncomputable abbrev block_0x407044 : Nat := 51
noncomputable abbrev block_0x407060 : Nat := 52
noncomputable abbrev block_0x407068 : Nat := 53
noncomputable abbrev block_0x407074 : Nat := 54
noncomputable abbrev block_0x407084 : Nat := 55
noncomputable abbrev block_0x40708e : Nat := 56
noncomputable abbrev block_0x4070a2 : Nat := 57
noncomputable abbrev block_0x4070ab : Nat := 58
noncomputable abbrev block_0x4070b5 : Nat := 59
noncomputable abbrev block_0x4070d1 : Nat := 60
noncomputable abbrev block_0x4070d6 : Nat := 61
noncomputable abbrev block_0x4070f3 : Nat := 62
noncomputable abbrev block_0x4070fb : Nat := 63
noncomputable abbrev block_0x407106 : Nat := 64
noncomputable abbrev block_0x40710e : Nat := 65
noncomputable abbrev block_0x407130 : Nat := 66
noncomputable abbrev block_0x407142 : Nat := 67
noncomputable abbrev block_0x407167 : Nat := 68
noncomputable abbrev block_0x407183 : Nat := 69
noncomputable abbrev block_0x4071b0 : Nat := 70
noncomputable abbrev block_0x4071d4 : Nat := 71
noncomputable abbrev block_0x4071fa : Nat := 72
noncomputable abbrev block_0x4071fb : Nat := 73
noncomputable abbrev block_0x407202 : Nat := 74
noncomputable abbrev block_0x407203 : Nat := 75
noncomputable abbrev block_0x407214 : Nat := 76
noncomputable abbrev block_0x40722a : Nat := 77
noncomputable abbrev block_0x407231 : Nat := 78
noncomputable abbrev block_0x407240 : Nat := 79
noncomputable abbrev block_0x40724b : Nat := 80
noncomputable abbrev block_0x407250 : Nat := 81
noncomputable abbrev block_0x40725a : Nat := 82
noncomputable abbrev block_0x407263 : Nat := 83
noncomputable abbrev block_0x407268 : Nat := 84
noncomputable abbrev block_0x407273 : Nat := 85
noncomputable abbrev block_0x40727c : Nat := 86
noncomputable abbrev block_0x407291 : Nat := 87
noncomputable abbrev block_0x40729a : Nat := 88
noncomputable abbrev block_0x4072a3 : Nat := 89
noncomputable abbrev block_0x4072b2 : Nat := 90
noncomputable abbrev block_0x4072bf : Nat := 91
noncomputable abbrev block_0x4072e2 : Nat := 92
noncomputable abbrev block_0x4072eb : Nat := 93
noncomputable abbrev block_0x4072f0 : Nat := 94
noncomputable abbrev block_0x4072fd : Nat := 95
noncomputable abbrev block_0x407312 : Nat := 96
noncomputable abbrev block_0x407336 : Nat := 97
noncomputable abbrev block_0x40734b : Nat := 98
noncomputable abbrev block_0x40735f : Nat := 99
noncomputable abbrev block_0x407383 : Nat := 100
noncomputable abbrev block_0x4073bf : Nat := 101
noncomputable abbrev block_0x4073cd : Nat := 102
noncomputable abbrev block_0x4073e3 : Nat := 103
noncomputable abbrev block_0x407403 : Nat := 104
noncomputable abbrev block_0x40740d : Nat := 105
noncomputable abbrev block_0x40741d : Nat := 106
noncomputable abbrev block_0x40743d : Nat := 107
noncomputable abbrev block_0x407453 : Nat := 108
noncomputable abbrev block_0x40745d : Nat := 109
noncomputable abbrev block_0x40746f : Nat := 110
noncomputable abbrev block_0x407484 : Nat := 111
noncomputable abbrev block_0x4074b0 : Nat := 112
noncomputable abbrev block_0x4074ba : Nat := 113
noncomputable abbrev block_0x4074c0 : Nat := 114
noncomputable abbrev block_0x4074c1 : Nat := 115
noncomputable abbrev block_0x4074c9 : Nat := 116
noncomputable abbrev block_0x4074ef : Nat := 117
noncomputable abbrev block_0x4074fd : Nat := 118
noncomputable abbrev block_0x407500 : Nat := 119
noncomputable abbrev block_0x407509 : Nat := 120
noncomputable abbrev block_0x40750d : Nat := 121
noncomputable abbrev block_0x407521 : Nat := 122
noncomputable abbrev block_0x40754b : Nat := 123
noncomputable abbrev block_0x40755b : Nat := 124
noncomputable abbrev block_0x407564 : Nat := 125
noncomputable abbrev block_0x407589 : Nat := 126
noncomputable abbrev block_0x4075a0 : Nat := 127
noncomputable abbrev block_0x4075a9 : Nat := 128
noncomputable abbrev block_0x4075ad : Nat := 129
noncomputable abbrev block_0x4075b8 : Nat := 130
noncomputable abbrev block_0x4075d1 : Nat := 131
noncomputable abbrev block_0x4075e7 : Nat := 132
noncomputable abbrev block_0x407607 : Nat := 133
noncomputable abbrev block_0x407625 : Nat := 134
noncomputable abbrev block_0x407649 : Nat := 135
noncomputable abbrev block_0x407660 : Nat := 136

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 137 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 137 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.alloc_slot
